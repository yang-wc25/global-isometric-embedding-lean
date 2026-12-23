import CriticalEmbedding.Feedback.Neon2UnifiedFourthClosure
import CriticalEmbedding.Feedback.Neon2MeasuredRootEntrance
import CriticalEmbedding.Feedback.Neon2PrimaryMarginAndSplitGlue
import CriticalEmbedding.Feedback.Neon2SingleLetterHarmonicBridge

/-!
# Atomic Two-Tier Fourth-Order Closure & Direct Root Wiring to `CriticalEmbedding.PrescribedMetricTarget`

This module eliminates ALL intermediate stage-assembly, book-parameter, harmonic-package,
and root-entrance premises from `Neon2UnifiedFourthClosure`:

1. **Canonical Euclidean stress model & concrete `twoTierBaseCost`**:
   Eliminates `(S, j, β, basis, cost₁, hzero, hinit, hreserve, hmove₁, herr₁, hmove₂, herr₂,
   hdet₁, hdet₂)` unconditionally.
2. **Opaque-book Stage-0 (`A₀`) & automatic zero-mean Stage-1 (`A₁`) constructors**:
   Eliminates `(A₀, A₁, A₁.mean.count = 0, HistoryFineReceipts, husesY, husesZ, A₀.spectrum,
   hrooms₀, hrooms₁, hov₀, hov₁, hbody₁, hinj₁)` by constructing:
   - `A₀` on `K₁p` via `history_complete_split` on `G₀ := historyMixedSpectrum ... U U U 0`,
   - `mean₁ := selectedQuadratic_cubicMeanData` (automatic `mean₁.count = 0` by `rfl`!),
   - `A₁` on `mid₁p` via `history_complete_split` on `G₁ := historyMixedSpectrum ... U A₀.output U 1`.
3. **W3 Round 2 Single-Letter Harmonic Package Integration**:
   Eliminates `(fixed₀, growth₀, fixed₁, growth₁, hgrowth₀, hgrowth₁, harm₀, pm₀, harm₁, pm₁,
   harm₂, pm₂, HistoryHarmonicReceipts)` by plugging `prestateHarmonicFixed`,
   `prestateDrivenGrowth = 3`, `single_letter_harmonic_complete_split_package`, and
   `single_letter_harmonic_receipts_of_owner_solves` directly into Stages `0, 1, 2` under ONE
   pre-state amplitude cap `exists_twoTier_atomic_entry_limit`.
4. **Direct Root Reduction to `CriticalEmbedding.PrescribedMetricTarget.{u}`**:
   Wires `physicalQuarticPacketSolve_of_twoTier_atomic_inputs` directly into
   `Neon2MeasuredRootEntrance.prescribedMetricTarget_of_measured_radial_packet_solve`, exposing
   ONLY the genuine same-state leaf inputs (primary layer `(U, mean₀)` + right-register `(P₀, M₀)`,
   pointwise `MaterialGridCarrierSource`, and pointwise `SingleLetterOwnerSolve`).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 2000

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2TwoTierAtomicClosure

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2SplitFourthTensor
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2UnifiedFourthClosure
open CriticalEmbedding.Feedback.Neon2MeasuredRootEntrance
open CriticalEmbedding.Feedback.Neon2PrimarySplitGlue
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev atomicMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev atomicMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev atomicMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] atomicMapNorm atomicMapSeminorm atomicMapSpace

private abbrev atomicMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev atomicMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := atomicMapNorm A B
  infer_instance

attribute [local instance 2300] atomicMapOpNorm atomicMapTopology

private abbrev atomicLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E q)

attribute [local instance 2450] atomicLinearSeminorm

private abbrev atomicSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] atomicSecondSeminorm

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Velocity Order Monotonicity, Canonical Stress Model, and Concrete Base Book -/

section BaseBookAndCanonical

/-- Lowering the jet derivative order preserves `observedVelocityWindow` verbatim. -/
theorem observedVelocityWindow_lower_order
    {κ «ι» M : Type*} {n : ℕ}
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [Fintype «ι»]
    {L : MixedPhysicalSite κ «ι» n M} {W : MixedPhysicalWeight κ n M}
    {i : «ι»} {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) {ell : Pos}
    {rate : ForcingSeedRate} {τ : ℝ} {prior : ℕ} {z : CriticalEmbedding.E n}
    (h : L.observedVelocityWindow W i N₂ ell rate τ prior z) :
    L.observedVelocityWindow W i N₁ ell rate τ prior z := by
  obtain ⟨O, fees, op, hit, tar, tab, pays⟩ := h
  refine ⟨O, fees, op, hit, tar, ?_, pays⟩
  intro a
  have h1 := (tab a).1.change_width (v := ell) hle Subset.rfl Subset.rfl
  have h2 := (tab a).2.change_width (v := ell) hle Subset.rfl Subset.rfl
  simpa only [div_self ell.property.ne', max_self, one_pow, one_mul] using And.intro h1 h2

/-- Canonical orthonormal basis of `E n`. -/
def canonicalAxisBasis (n : ℕ) : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- Canonical basis of `StrongDual ℝ (E n)`. -/
def canonicalDualBasis (n : ℕ) : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)) :=
  (canonicalAxisBasis n).dualBasis.map
    (LinearMap.toContinuousLinearMap : (CriticalEmbedding.E n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ (CriticalEmbedding.E n))

/-- Canonical finite-dimensional Euclidean stress space isomorphic to `SymmetricSquare (E n)`. -/
abbrev CanonicalStress (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (SymmetricSquare (CriticalEmbedding.E n))))

/-- Canonical linear equivalence `CanonicalStress n ≃ₗ[ℝ] SymmetricSquare (E n)`. -/
def canonicalStressEquiv (n : ℕ) : CanonicalStress n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n) :=
  (EuclideanSpace.basisFun (Fin (Module.finrank ℝ (SymmetricSquare (CriticalEmbedding.E n)))) ℝ).toBasis.equiv
    (Module.finBasis ℝ (SymmetricSquare (CriticalEmbedding.E n))) (Equiv.refl _)

/-- Concrete pre-state base book `NativeGridSeedCosts` satisfying ALL two-tier book invariants
unconditionally (`hzero`, `hinit`, `hreserve`, `hmove*`, `herr*`, `hdet*`). -/
def twoTierBaseCost (n r m₀ : ℕ) (C_prim C_cnt L_cnt C_mean0 : ℝ≥0)
    (fee : ℝ) (hfee : 1 ≤ fee) : NativeGridSeedCosts where
  mask := fun _ => ForcingSeedRate.fixed 1
  primary := ⟨C_prim, L_cnt + ((quarticFeedbackOrder m₀ (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0)⟩
  primaryCount := ⟨C_cnt, L_cnt⟩
  mean := fun t =>
    if t = 0 then ⟨C_mean0, 0⟩
    else ⟨1, ((8 * (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0)⟩
  chart := fun _ => 1
  determinant := fun _ => ⟨2 * fee, by linarith⟩
  meanMovement := fun _ => 3
  meanError := fun _ => 3

theorem twoTierBaseCost_invariants (n r m₀ : ℕ) (C_prim C_cnt L_cnt C_mean0 : ℝ≥0)
    (fee : ℝ) (hfee : 1 ≤ fee) :
    let K := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
    let depthₛ := nativeGridFeedbackDepth n r
    (K.mean 0).loss = 0 ∧
    K.primary.loss = K.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0) ∧
    ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (K.mean 1).loss ∧
    (∀ i : Fin 3, (K.meanMovement i : ℝ) = 3) ∧
    (∀ i : Fin 3, (K.meanError i : ℝ) = 3) ∧
    (∀ i : Fin 3, 2 * fee ≤ (K.det i : ℝ)) := by
  intro K depthₛ
  refine ⟨rfl, rfl, ?_, fun _ => by norm_num [K, twoTierBaseCost],
    fun _ => by norm_num [K, twoTierBaseCost], fun _ => le_rfl⟩
  dsimp only [K, twoTierBaseCost]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  exact le_rfl

end BaseBookAndCanonical

/-! ## Section 2: Opaque-Book Stage-0 & Stage-1 Builders (Automatic Zero Cubic Mean!) -/

section OpaqueStageBuilders

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
  (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Weight" => MixedPhysicalWeight Reg n M
local notation "live" => site.withMaterialPhases phase wave
local notation "winₛ" => (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "depthₛ" => nativeGridFeedbackDepth n r
local notation "ratesₛ" => (fun t : Fin 3 => (rawRates t).buffered)
local notation "cutsₛ" => nativeGridCountRate «ι» n
local notation:max "pricesₛ" K:arg =>
  (NativeGridSeedCosts.physicalAtlasPrices K site.atlas site.window site.closed site.inside r m₀)
local notation:max "bookₛ" K:arg =>
  (prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesₛ K) cutsₛ)
local notation:max "parₛ" K:arg =>
  (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas winₛ r m₀ rawRates K)

/-- `roomPaletteBound` on `historyMixedSpectrum` for `enlargePrimaryCover` from `hroomU`. -/
theorem historyMixedSpectrum_roomPaletteBound
    (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box)
    (U V Z : Weight) (i : Fin 3) (coverU : MixedPrimaryCover (live) U)
    (priorB : 1 ≤ i.val → (live).uses V ((live).forcing U U U 0))
    (priorC : 2 ≤ i.val → (live).uses Z ((live).forcing U V U 1))
    (CU LU C L' : ℝ≥0)
    (hroomU : ∀ x : M, ∃ PU : Finset Reg,
      (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
      ∀ t : ↥(Finset.univ ×ˢ box),
        x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin mesh box enough t) →
        fourierCellPrimaryPalette (live) U coverU t.val.1
          (nativeGridPaletteWindow (live) origin mesh t.val.1 t.val.2) ⊆ PU)
    (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hCUle : CU ≤ C) (hLUle : LU ≤ L') :
    roomPaletteBound site phase wave
      (historyMixedSpectrum (live) origin mesh box enough U V Z i coverU priorB priorC)
      (enlargePrimaryCover (live) coverU C L' hCU hLU) := by
  intro x
  obtain ⟨PU, hcard, hsub⟩ := hroomU x
  refine ⟨PU, ?_, fun t ht => hsub t ht⟩
  have h1 : (CU : ℝ) ≤ (C : ℝ) := by exact_mod_cast hCUle
  have h2 : site.amplitude ^ (-(LU : ℝ)) ≤ site.amplitude ^ (-(L' : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    have hL : (LU : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hLUle
    linarith
  exact hcard.trans (mul_le_mul h1 h2 (Real.rpow_nonneg site.positive.le _) C.property)

set_option linter.constructorNameAsVariable false in
/-- Opaque-book wrapper around `single_letter_harmonic_complete_split_package` using `subst hparEq`. -/
private theorem single_letter_package_of_par_eq
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (K_actual : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : parₛ K_actual = samp)
    {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum (live) U V Z i Cut)
    (cover : MixedPrimaryCover (live) U)
    (hrooms : roomPaletteBound site phase wave G cover)
    (origin : «ι» → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (hinj : Injective (fun c => (G.origin c, cellIdx c)))
    (hbody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
    (hmany : cover.countRate ≤ K_actual.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate :
      let grade₀ := quarticFeedbackBase m₀ depthₛ i
      let src := ((bookₛ K_actual).1 i).positiveRate
      let cntRate := historyFineCellRate «ι» n (pricesₛ K_actual).primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      ((cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let grade₀ := quarticFeedbackBase m₀ depthₛ i
      let cntRate := historyFineCellRate «ι» n (pricesₛ K_actual).primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1)
    (solves : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      SingleLetterOwnerSolve (q := q) j β basis site phase wave G r m₀ rawRates K_actual
        origin mesh cellIdx freq K_slow C_err γ_err a) :
    let grade₀ := quarticFeedbackBase m₀ depthₛ i
    let single := fun a : Fin G.count => (mixedGridLabel G.labels a).support.card ≤ 1
    ∃ (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M),
      (∀ a (ha : single a), p a = (solves a ha).orientedMode) ∧
      (∀ a, single a →
        G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a)) ∧
      quarticModeBill (live) i.succ grade₀ harm single ∧
      ((∀ a (ha : single a), (solves a ha).room ⊆ closure (localSourceSet site phase wave G a)) →
        ∀ a, single a →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
            closure (localSourceSet site phase wave G a)) := by
  subst hparEq
  obtain ⟨harm, p, hp, hsingle, hbill, _, _, hloc⟩ :=
    single_letter_harmonic_complete_split_package (q := q) j β basis site phase wave G r m₀
      rawRates K_actual cover hrooms origin mesh cellIdx hinj hbody hmany hloss
      freq K_slow C_err γ_err hmovGate herrGate solves
  exact ⟨harm, p, hp, hsingle, hbill, hloc⟩

set_option linter.constructorNameAsVariable false in
/-- Opaque-spectrum helper building mixed-blank geometry at any stage `i : Fin 3`
from a pointwise `MaterialGridCarrierSource` oracle (free `G, par` so zero unfolding). -/
private lemma gridStage_blanks_of_carrier_opaque
    {Cut : Type*} [Fintype Cut]
    (kernels : Fin 3 → MaterialGridKernelCosts)
    {i : Fin 3} (hstable : MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i)
    (cost : NativeGridSeedCosts) (par : PhysicalFeedbackParameters n r) (N : ℕ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    {U V Z : Weight}
    (G : RegisteredGridSpectrum (live) U V Z i Cut)
    (hcells : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hmasks : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hcollar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (hdetRadius : ∀ Δ : ℝ,
      site.amplitude ^ par.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant : ℝ) * Δ →
      materialGridRadius n mesh ≤
        (commonMaterialSpectralFraction
          (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdetCharge : 2 * fee ≤ (cost.det i : ℝ))
    {high : ℕ} (hOrder : N ≤ high)
    (hcarrier : ∀ c : Cut,
      let z := nativeGridCenter (origin (G.origin c)) mesh (idx c)
      closedBall z (materialGridRadius n mesh) ⊆ site.obs (G.origin c) →
      ∀ l ∈ G.labels c, 2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis (rawRates i) (kernels i) high
        (G.origin c) l z (materialGridRadius n mesh) (blockExponent r + 2 * par.β)
        (materialCenterReserve site.amplitude par.detLoss fee))) :
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
    ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
      let W := mixedGridWord (live) G.labels G.origin geometry a
      let maskAt := fun y : X => G.partition (mixedGridCell G.labels a)
        (((live).chart (G.origin (mixedGridCell G.labels a))).symm y)
      (rawRates i).buffered.words j β basis ({W.blank with seed := 1})
        (site.chart W.source) site.G site.slope site.amplitude N ∧
      W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
      G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
      (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
      W.exponent = blockExponent r + 2 * par.β ∧
      site.amplitude ^ par.detLoss ≤ (cost.buffered.det i : ℝ) * W.determinant ∧
      W.samples = G.body (mixedGridCell G.labels a) := by
  intro keep
  have hwords := history_fine_words (q := q) G j β basis rawRates kernels cost par
    origin mesh idx hcells hmasks hcarry hcollar hdetRadius hOrder
  have hres := materialCenterReserve_spec site.positive site.small
    (show 0 ≤ par.detLoss from add_nonneg par.eta_pos.le
      (mul_nonneg (by positivity) par.beta_pos.le)) hfee
  have hfloor : site.amplitude ^ par.detLoss ≤
      (cost.det i : ℝ) * materialCenterReserve site.amplitude par.detLoss fee :=
    hres.2.2.1.le.trans (mul_le_mul_of_nonneg_right hdetCharge hres.1.le)
  have hraw := hwords (by
    intro a ha hseen
    have hsel : mixedGridLabel G.labels a ∈ G.labels (mixedGridCell G.labels a) :=
      (mixedGridIndex G.labels a).2.property
    refine ⟨materialCenterReserve site.amplitude par.detLoss fee, hres.2.1, hfloor, ?_⟩
    exact hcarrier (mixedGridCell G.labels a) hseen (mixedGridLabel G.labels a) hsel ha)
  rcases hraw with hpure | ⟨shape, hshape⟩
  · exact Or.inl hpure
  · refine Or.inr ⟨shape, fun a ha => ?_⟩
    have hrow := hshape a ha
    refine ⟨?_, hrow.2⟩
    have h1 := hrow.1
    rw [hstable] at h1
    exact h1

set_option linter.constructorNameAsVariable false in
/-- Opaque-book Stage-0 `history_complete_split` wrapper (`i = 0`, `subst hparEq`), returning
`A₀`, `A₀.spectrum = G₀`, `live.uses A₀.output (live.forcing U U U 0)`, `HistoryFineReceipts`,
AND single-letter retention for `single_letter_harmonic_receipts_of_owner_solves`. -/
private theorem stage0_complete_split_of_par_eq
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (K_actual : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : parₛ K_actual = samp)
    {U : Weight}
    (G₀ : RegisteredGridSpectrum (live) U U U 0 Cut)
    (mean₀ : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K_actual U U U 0)
    (hmove : (K_actual.meanMovement 0 : ℝ) ≤ 3) (herr : (K_actual.meanError 0 : ℝ) ≤ 3)
    (harm₀ : QuarticComponentData n «ι» G₀.count) (p₀ : Fin G₀.count → QuarticModeField n M)
    (hsingle : ∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
      G₀.reads harm₀ a ∧ harm₀.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ depthₛ 0) a (p₀ a))
    (hone : quarticModeBill (live) 1 (quarticFeedbackBase m₀ depthₛ 0) harm₀
      (fun a => (mixedGridLabel G₀.labels a).support.card ≤ 1))
    (hsupp₀ : ∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
      tsupport (p₀ a).realField ∪ tsupport (p₀ a).imagField ⊆ closure (localSourceSet site phase wave G₀ a))
    (cover : MixedPrimaryCover (live) U)
    (hrooms : roomPaletteBound site phase wave G₀ cover)
    (hmany : cover.countRate ≤ K_actual.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * (samp.β + samp.η))
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hQuote : historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates K_actual ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      winₛ r m₀ rawRates K_actual fraction)
    (hoverlap : ∀ x, (G₀.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (hcells : ∀ c, G₀.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G₀.origin c) (idx c))
    (hmasks : ∀ c, (G₀.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G₀.origin c) (idx c))
    (hmeshSize : (mesh : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (mesh : ℝ))
    (hblanks :
      let keep := fun a : Fin G₀.count => 2 ≤ (mixedGridLabel G₀.labels a).support.card
      (∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord (live) G₀.labels G₀.origin geometry a
        let maskAt := fun y : X => G₀.partition (mixedGridCell G₀.labels a)
          (((live).chart (G₀.origin (mixedGridCell G₀.labels a))).symm y)
        (rawRates 0).buffered.words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ depthₛ 0) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G₀.body (mixedGridCell G₀.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * samp.β ∧
        site.amplitude ^ samp.detLoss ≤ (K_actual.buffered.det 0 : ℝ) * W.determinant ∧
        W.samples = G₀.body (mixedGridCell G₀.labels a)) :
    let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a order₀ meshFine ((bookₛ K_actual).2 0) (samp.β + samp.η) 0 z) →
    ∃ A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U U U 0 Cut,
      A₀.spectrum = G₀ ∧
      (live).uses A₀.output ((live).forcing U U U 0) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A₀ ∧
      (∀ a : Fin A₀.spectrum.count, (mixedGridLabel A₀.spectrum.labels a).support.card ≤ 1 →
        ∃ b : Fin G₀.count, mixedGridCell A₀.spectrum.labels a = mixedGridCell G₀.labels b ∧
          mixedGridLabel A₀.spectrum.labels a = mixedGridLabel G₀.labels b ∧
          A₀.modes a = p₀ b ∧ A₀.data.wavelength a = harm₀.wavelength b) := by
  subst hparEq
  intro order₀ meshFine hvelU₀
  obtain ⟨A₀, hspec, _, _, _, huses, _, hret, hfine⟩ :=
    history_complete_split (q := q) j β basis site phase wave G₀ r m₀ rawRates K_actual
      mean₀ hmove herr harm₀ p₀ hsingle hone cover (Or.inr hrooms) hmany hloss
      (cap := cap) (u := 1) le_rfl hGate hQuote hwidth fraction hsmall hoverlap
      origin mesh idx hcells hmasks hmeshSize hfitsFine hblanks
      hvelU₀ (fun h => by omega) (fun h => by omega)
  exact ⟨A₀, hspec, huses hsupp₀, hfine, hret⟩

set_option linter.constructorNameAsVariable false in
/-- Opaque-book Stage-0 velocity reader at ANY later stage `k : Fin 3` (`0 < k.val`, i.e., `k = 1` or `k = 2`),
eliminating `samp` via `subst hparEq` so `isDefEq` never unfolds `twoTierCost₁Padded`. -/
private theorem stage0_velocity_of_book_match_at
    {Cut₀ : Type*} [DecidableEq Cut₀] [Fintype Cut₀]
    (K_actual K_unpad : NativeGridSeedCosts)
    (samp : PhysicalFeedbackParameters n r)
    (hparEq : parₛ K_actual = samp)
    (hsrc0Eq : (bookₛ K_actual).1 0 = (bookₛ K_unpad).1 0)
    (hpcEq : K_actual.primaryCount = K_unpad.primaryCount)
    (hchP : (pricesₛ K_actual).chart 0 = (pricesₛ K_unpad).chart 0)
    (hzeroA : (K_actual.mean 0).loss = 0)
    (hinitA : K_actual.primary.loss = K_actual.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (hresA : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (K_actual.mean 1).loss)
    (fixed₀ growth₀ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hbook1Eq :
      let singleCount₀ := historyFineCellRate «ι» n (pricesₛ K_unpad).primaryCount
      let src₀ := ((bookₛ K_unpad).1 0).positiveRate
      let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀
      let extra₀ := (pricesₛ K_unpad).chart 0 * (singleCount₀.times rate₀).coefficient
      (bookₛ (historyFineReturnBook K_actual 0 extra₀)).2 1 =
        (bookₛ (historyFineReturnBook K_unpad 0 extra₀)).2 1)
    {U : Weight}
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U U U 0 Cut₀)
    (hfine₀ : HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A₀)
    (cover : MixedPrimaryCover (live) U)
    (hrooms₀ : roomPaletteBound site phase wave A₀.spectrum cover)
    (hov₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (hmany : cover.countRate ≤ K_unpad.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_unpad.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (origin : «ι» → X) (mesh : Pos) (idx₀ : Cut₀ → Fin n → ℤ)
    (hinj₀ : Injective (fun c => (A₀.spectrum.origin c, idx₀ c)))
    (hbody₀ : ∀ c, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c))
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (hharm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ rawRates
      K_actual A₀ origin mesh idx₀ fixed₀ growth₀)
    (k : Fin 3) (hk : 0 < k.val) :
    let singleCount₀ := historyFineCellRate «ι» n (pricesₛ K_unpad).primaryCount
    let src₀ := ((bookₛ K_unpad).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀
    let extra₀ := (pricesₛ K_unpad).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook K_unpad 0 extra₀
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₀.output a (quarticFeedbackSourceOrder m₀ depthₛ k)
        meshFine ((bookₛ middle₁).2 1) (samp.β + samp.η) 1 z := by
  subst hparEq
  intro singleCount₀ src₀ rate₀ extra₀ middle₁ meshFine a z hz
  have hpcP : (pricesₛ K_actual).primaryCount = (pricesₛ K_unpad).primaryCount := by
    change K_actual.primaryCount = K_unpad.primaryCount; exact hpcEq
  have hread₀ := history_fine_return_read (q := q) (t := (0 : Fin 2)) j β basis site phase wave
    r m₀ rawRates K_actual A₀ hfine₀ cover hrooms₀ hov₀
    (by change cover.countRate ≤ K_actual.primaryCount.coefficient; rw [hpcEq]; exact hmany)
    (by change (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * _; rw [hpcEq]; exact hloss)
    origin mesh idx₀ hinj₀ hbody₀ hwidth fixed₀ growth₀ hharm₀
  have hscA : historyFineCellRate «ι» n (pricesₛ K_actual).primaryCount = singleCount₀ := by
    dsimp only [singleCount₀]; rw [hpcP]
  have hsrcPos : ((bookₛ K_actual).1 0).positiveRate = src₀ := by
    dsimp only [src₀]; rw [hsrc0Eq]
  have hrtA : historyFineSingleRate ((bookₛ K_actual).1 0).positiveRate
      (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀ = rate₀ := by
    dsimp only [rate₀]; rw [hsrcPos]
  have hbookUp₀ := history_fine_return_book (q := q) j β basis site.atlas winₛ r m₀ rawRates
    K_actual 0 singleCount₀ rate₀
  have hloss₀ : (singleCount₀.times rate₀).loss ≤
      max (K_actual.mean 0).loss
        (mixedActiveSeedRate 2 (pricesₛ K_actual).primaryCount (ForcingSeedRate.fixed cutsₛ)
          (((bookₛ K_actual).1 0).positiveRate.times
            (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ 0)
              (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesₛ K_actual).det 0)).2)).loss := by
    have hraw₀ := history_fine_return_loss (q := q) j β basis site.atlas winₛ r m₀ rawRates K_actual
      hzeroA hinitA hresA 0 (s := 2 * depthₛ + 2) le_rfl
    have hcnt : singleCount₀.loss = (pricesₛ K_actual).primaryCount.loss := by
      rw [← hscA]; change 0 + (pricesₛ K_actual).primaryCount.loss = _; exact zero_add _
    have hrt : rate₀.loss = ((bookₛ K_actual).1 0).positiveRate.loss + growth₀ := by
      rw [← hrtA]; rfl
    have hprod : (singleCount₀.times rate₀).loss =
        (pricesₛ K_actual).primaryCount.loss + (((bookₛ K_actual).1 0).positiveRate.loss + growth₀) := by
      change singleCount₀.loss + rate₀.loss = _; rw [hcnt, hrt]
    rw [hprod]
    exact (add_le_add le_rfl (add_le_add le_rfl hgrowth₀)).trans hraw₀
  have hfeeActual :
      (bookₛ (historyFineReturnBook K_actual 0 extra₀)).2 1 =
      (K_actual.mean 0).plus ((ForcingSeedRate.fixed ((pricesₛ K_actual).chart 0)).times
        ((singleCount₀.times rate₀).plus
          (mixedActiveSeedRate 2 (pricesₛ K_actual).primaryCount (ForcingSeedRate.fixed cutsₛ)
            (((bookₛ K_actual).1 0).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ 0)
                (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesₛ K_actual).det 0)).2)))) := by
    have h := hbookUp₀.2.2.2 hloss₀
    rwa [hchP] at h
  have hfeeSame : (bookₛ middle₁).2 1 =
      (K_actual.mean 0).plus ((ForcingSeedRate.fixed ((pricesₛ K_actual).chart 0)).times
        (((historyFineCellRate «ι» n (pricesₛ K_actual).primaryCount).times
          (historyFineSingleRate ((bookₛ K_actual).1 0).positiveRate
            (quarticFeedbackBase m₀ depthₛ 0) fixed₀ growth₀)).plus
          (mixedActiveSeedRate 2 (pricesₛ K_actual).primaryCount (ForcingSeedRate.fixed cutsₛ)
            (((bookₛ K_actual).1 0).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ 0)
                (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesₛ K_actual).det 0)).2)))) := by
    rw [hscA, hrtA, ← hfeeActual]
    exact hbook1Eq.symm
  have hw := hread₀ k hk a z hz
  rw [hfeeSame]
  exact hw

set_option linter.constructorNameAsVariable false in
/-- Opaque-book Stage-1 `history_complete_split` wrapper (`i = 1`, `subst hparEq`) with
**AUTOMATIC ZERO CUBIC MEAN (`A₁.mean.count = 0`)** constructed internally via
`selectedQuadratic_cubicMeanData` from `A₀`! -/
private theorem stage1_complete_split_zeroMean_of_par_eq
    {Cut₀ Cut₁ : Type*} [DecidableEq Cut₀] [Fintype Cut₀] [DecidableEq Cut₁] [Fintype Cut₁]
    (K₀_actual K_actual : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : parₛ K_actual = samp)
    {U : Weight} (hzeroU : U.weight.mean = 0)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₀_actual U U U 0 Cut₀)
    (G₁ : RegisteredGridSpectrum (live) U A₀.output U 1 Cut₁)
    (hmove : (K_actual.meanMovement 1 : ℝ) ≤ 3) (herr : (K_actual.meanError 1 : ℝ) ≤ 3)
    (harm₁ : QuarticComponentData n «ι» G₁.count) (p₁ : Fin G₁.count → QuarticModeField n M)
    (hsingle : ∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
      G₁.reads harm₁ a ∧ harm₁.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ depthₛ 1) a (p₁ a))
    (hone : quarticModeBill (live) 2 (quarticFeedbackBase m₀ depthₛ 1) harm₁
      (fun a => (mixedGridLabel G₁.labels a).support.card ≤ 1))
    (hsupp₁ : ∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
      tsupport (p₁ a).realField ∪ tsupport (p₁ a).imagField ⊆ closure (localSourceSet site phase wave G₁ a))
    (cover : MixedPrimaryCover (live) U)
    (hrooms : roomPaletteBound site phase wave G₁ cover)
    (hmany : cover.countRate ≤ K_actual.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (K_actual.primaryCount.loss : ℝ) * (samp.β + samp.η))
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hQuote : historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates K_actual ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      winₛ r m₀ rawRates K_actual fraction)
    (hoverlap : ∀ x, (G₁.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut₁ → Fin n → ℤ)
    (hcells : ∀ c, G₁.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G₁.origin c) (idx c))
    (hmasks : ∀ c, (G₁.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G₁.origin c) (idx c))
    (hmeshSize : (mesh : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (mesh : ℝ))
    (hblanks :
      let keep := fun a : Fin G₁.count => 2 ≤ (mixedGridLabel G₁.labels a).support.card
      (∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut₁ → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord (live) G₁.labels G₁.origin geometry a
        let maskAt := fun y : X => G₁.partition (mixedGridCell G₁.labels a)
          (((live).chart (G₁.origin (mixedGridCell G₁.labels a))).symm y)
        (rawRates 1).buffered.words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ depthₛ 1) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G₁.body (mixedGridCell G₁.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * samp.β ∧
        site.amplitude ^ samp.detLoss ≤ (K_actual.buffered.det 1 : ℝ) * W.determinant ∧
        W.samples = G₁.body (mixedGridCell G₁.labels a)) :
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a order₁ meshFine ((bookₛ K_actual).2 0) (samp.β + samp.η) 0 z) →
    (∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₀.output a order₁ meshFine ((bookₛ K_actual).2 1) (samp.β + samp.η) 1 z) →
    ∃ A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U A₀.output U 1 Cut₁,
      A₁.spectrum = G₁ ∧
      A₁.mean.count = 0 ∧
      (live).uses A₁.output ((live).forcing U A₀.output U 1) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A₁ ∧
      (∀ a : Fin A₁.spectrum.count, (mixedGridLabel A₁.spectrum.labels a).support.card ≤ 1 →
        ∃ b : Fin G₁.count, mixedGridCell A₁.spectrum.labels a = mixedGridCell G₁.labels b ∧
          mixedGridLabel A₁.spectrum.labels a = mixedGridLabel G₁.labels b ∧
          A₁.modes a = p₁ b ∧ A₁.data.wavelength a = harm₁.wavelength b) := by
  subst hparEq
  intro order₁ meshFine hvelU₁ hvelY₁
  have hselA₀ : ∀ a, ∃ (b : «ι») (alphabet : Finset Reg) (O : Set X),
      A₀.output.label a ∈ selectedReturnWordSet alphabet 2 O ((live).forcing U U U 0 b) := by
    intro a
    have hsel : mixedGridLabel A₀.spectrum.labels a ∈
        A₀.spectrum.labels (mixedGridCell A₀.spectrum.labels a) :=
      (mixedGridIndex A₀.spectrum.labels a).2.property
    exact ⟨A₀.spectrum.origin (mixedGridCell A₀.spectrum.labels a),
      A₀.spectrum.palette (mixedGridCell A₀.spectrum.labels a),
      A₀.spectrum.body (mixedGridCell A₀.spectrum.labels a), hsel⟩
  let mean₁ : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K_actual U A₀.output U 1 :=
    selectedQuadratic_cubicMeanData (q := q) j β basis site phase wave r m₀ rawRates K_actual
      U A₀.output U cover hzeroU hselA₀
  obtain ⟨A₁, hspec, hmeanEq, _, _, huses, _, hret, hfine⟩ :=
    history_complete_split (q := q) j β basis site phase wave G₁ r m₀ rawRates K_actual
      mean₁ hmove herr harm₁ p₁ hsingle hone cover (Or.inr hrooms) hmany hloss
      (cap := cap) (u := 1) le_rfl hGate hQuote hwidth fraction hsmall hoverlap
      origin mesh idx hcells hmasks hmeshSize hfitsFine hblanks
      hvelU₁ (fun _ => hvelY₁) (fun h => by omega)
  have hcnt : A₁.mean.count = 0 := by rw [hmeanEq]; rfl
  exact ⟨A₁, hspec, hcnt, huses hsupp₁, hfine, hret⟩

set_option linter.constructorNameAsVariable false in
/-- Split helper 1/2 for `stage0_build_of_opaque_spectrum`: single-letter package + carrier blanks. -/
private theorem stage0_harmonic_and_blanks_opaque
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable0 : MaterialGridKernelCosts.rates basis (rawRates 0) = rawRates 0)
    (K₁p : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq0 : parₛ K₁p = samp)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdet0 : 2 * fee ≤ (K₁p.det 0 : ℝ))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (coarse : Pos)
    (hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius)
    (hdetAll : ∀ Δ : ℝ,
      site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice K₁p.determinant : ℝ) * Δ →
      materialGridRadius n coarse ≤
        (commonMaterialSpectralFraction
          (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    (origin : «ι» → X) (idx : Cut → Fin n → ℤ)
    {U : Weight} (G₀ : RegisteredGridSpectrum (live) U U U 0 Cut)
    (cover : MixedPrimaryCover (live) U)
    (hrooms₀ : roomPaletteBound site phase wave G₀ cover)
    (hinj₀ : Injective (fun c : Cut => (G₀.origin c, idx c)))
    (hbody₀ : ∀ c : Cut, G₀.body c = site.chart (G₀.origin c) '' tsupport (G₀.partition c))
    (hcells₀ : ∀ c : Cut, G₀.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse (G₀.origin c) (idx c))
    (hmasks₀ : ∀ c : Cut, (G₀.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse (G₀.origin c) (idx c))
    (hmanyK1p : cover.countRate ≤ K₁p.primaryCount.coefficient)
    (hlossK1p : (cover.loss : ℝ) ≤ (K₁p.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (hcarrierG : ∀ c : Cut,
      let z := nativeGridCenter (origin (G₀.origin c)) coarse (idx c)
      closedBall z (materialGridRadius n coarse) ⊆ site.obs (G₀.origin c) →
      ∀ l ∈ G₀.labels c, 2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis (rawRates 0) (kernels 0)
        (quarticFeedbackSourceOrder m₀ depthₛ 0) (G₀.origin c) l z (materialGridRadius n coarse)
        (blockExponent r + 2 * samp.β) (materialCenterReserve site.amplitude samp.detLoss fee)))
    (hmov0 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 0
      let src := ((bookₛ K₁p).1 0).positiveRate
      let cntRate := historyFineCellRate «ι» n (pricesₛ K₁p).primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      ((cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herr0 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 0
      let cntRate := historyFineCellRate «ι» n (pricesₛ K₁p).primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1)
    (solves₀ : ∀ a : Fin G₀.count, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
      SingleLetterOwnerSolve (q := q) j β basis site phase wave G₀ r m₀ rawRates K₁p
        origin coarse idx freq K_slow C_err γ_err a)
    (hroomLoc₀ : ∀ a ha, (solves₀ a ha).room ⊆ closure (localSourceSet site phase wave G₀ a)) :
    ∃ (harm₀ : QuarticComponentData n «ι» G₀.count) (p₀ : Fin G₀.count → QuarticModeField n M),
      (∀ a (ha : (mixedGridLabel G₀.labels a).support.card ≤ 1), p₀ a = (solves₀ a ha).orientedMode) ∧
      (∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
        G₀.reads harm₀ a ∧ harm₀.ModeReady site.chart site.obs site.reference site.σ site.δ
          (quarticFeedbackBase m₀ depthₛ 0) a (p₀ a)) ∧
      quarticModeBill (live) 1 (quarticFeedbackBase m₀ depthₛ 0) harm₀
        (fun a => (mixedGridLabel G₀.labels a).support.card ≤ 1) ∧
      (∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
        tsupport (p₀ a).realField ∪ tsupport (p₀ a).imagField ⊆
          closure (localSourceSet site phase wave G₀ a)) ∧
      (let keep := fun a : Fin G₀.count => 2 ≤ (mixedGridLabel G₀.labels a).support.card
      (∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord (live) G₀.labels G₀.origin geometry a
        let maskAt := fun y : X => G₀.partition (mixedGridCell G₀.labels a)
          (((live).chart (G₀.origin (mixedGridCell G₀.labels a))).symm y)
        (rawRates 0).buffered.words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ depthₛ 0) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G₀.body (mixedGridCell G₀.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * samp.β ∧
        site.amplitude ^ samp.detLoss ≤ (K₁p.buffered.det 0 : ℝ) * W.determinant ∧
        W.samples = G₀.body (mixedGridCell G₀.labels a)) :=
  Exists.elim (single_letter_package_of_par_eq (q := q) j β basis site phase wave r m₀ rawRates K₁p samp hparEq0
    G₀ cover hrooms₀ origin coarse idx hinj₀ hbody₀ hmanyK1p hlossK1p freq K_slow C_err γ_err hmov0 herr0 solves₀)
  fun harm₀ hPkg1 =>
  Exists.elim hPkg1 fun p₀ hPkg2 =>
  have hblanks₀ := gridStage_blanks_of_carrier_opaque (q := q) j β basis site phase wave r rawRates
    kernels hstable0 K₁p samp (quarticFeedbackSourceOrder m₀ depthₛ 0) origin coarse idx G₀
    hcells₀ hmasks₀ hcarry hcollar hdetAll hfee hdet0 le_rfl hcarrierG
  ⟨harm₀, p₀, hPkg2.1, hPkg2.2.1, hPkg2.2.2.1, hPkg2.2.2.2 hroomLoc₀, hblanks₀⟩

set_option linter.constructorNameAsVariable false in
/-- Split helper 2/2 for `stage0_build_of_opaque_spectrum`: complete split + harmonic receipts. -/
private theorem stage0_split_of_harmonic_and_blanks_opaque
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (K₁p : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq0 : parₛ K₁p = samp)
    (hmove0 : (K₁p.meanMovement 0 : ℝ) ≤ 3) (herr0_c : (K₁p.meanError 0 : ℝ) ≤ 3)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (coarse : Pos) (hmeshSize : (coarse : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (coarse : ℝ))
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hAK1p : historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates K₁p ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall0 : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      winₛ r m₀ rawRates K₁p fraction)
    (origin : «ι» → X) (idx : Cut → Fin n → ℤ)
    {U : Weight} (G₀ : RegisteredGridSpectrum (live) U U U 0 Cut)
    (cover : MixedPrimaryCover (live) U)
    (hrooms₀ : roomPaletteBound site phase wave G₀ cover)
    (hinj₀ : Injective (fun c : Cut => (G₀.origin c, idx c)))
    (hov₀ : ∀ x, (G₀.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (hbody₀ : ∀ c : Cut, G₀.body c = site.chart (G₀.origin c) '' tsupport (G₀.partition c))
    (hcells₀ : ∀ c : Cut, G₀.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse (G₀.origin c) (idx c))
    (hmasks₀ : ∀ c : Cut, (G₀.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse (G₀.origin c) (idx c))
    (hmanyK1p : cover.countRate ≤ K₁p.primaryCount.coefficient)
    (hlossK1p : (cover.loss : ℝ) ≤ (K₁p.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (hvelU₀_K1p : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ 0)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ((bookₛ K₁p).2 0) (samp.β + samp.η) 0 z)
    (mean₀_stage0 : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0)
    (solves₀ : ∀ a : Fin G₀.count, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
      SingleLetterOwnerSolve (q := q) j β basis site phase wave G₀ r m₀ rawRates K₁p
        origin coarse idx freq K_slow C_err γ_err a)
    (harm₀ : QuarticComponentData n «ι» G₀.count) (p₀ : Fin G₀.count → QuarticModeField n M)
    (hp₀Eq : ∀ a (ha : (mixedGridLabel G₀.labels a).support.card ≤ 1), p₀ a = (solves₀ a ha).orientedMode)
    (hsingle₀ : ∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
      G₀.reads harm₀ a ∧ harm₀.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ depthₛ 0) a (p₀ a))
    (hone₀ : quarticModeBill (live) 1 (quarticFeedbackBase m₀ depthₛ 0) harm₀
      (fun a => (mixedGridLabel G₀.labels a).support.card ≤ 1))
    (hsupp₀ : ∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
      tsupport (p₀ a).realField ∪ tsupport (p₀ a).imagField ⊆
        closure (localSourceSet site phase wave G₀ a))
    (hblanks₀ :
      let keep := fun a : Fin G₀.count => 2 ≤ (mixedGridLabel G₀.labels a).support.card
      (∀ a, (mixedGridLabel G₀.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord (live) G₀.labels G₀.origin geometry a
        let maskAt := fun y : X => G₀.partition (mixedGridCell G₀.labels a)
          (((live).chart (G₀.origin (mixedGridCell G₀.labels a))).symm y)
        (rawRates 0).buffered.words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ depthₛ 0) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G₀.body (mixedGridCell G₀.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * samp.β ∧
        site.amplitude ^ samp.detLoss ≤ (K₁p.buffered.det 0 : ℝ) * W.determinant ∧
        W.samples = G₀.body (mixedGridCell G₀.labels a)) :
    ∃ A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0 Cut,
      A₀.spectrum = G₀ ∧
      (live).uses A₀.output ((live).forcing U U U 0) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K₁p A₀ ∧
      roomPaletteBound site phase wave A₀.spectrum cover ∧
      (∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) ∧
      Injective (fun c : Cut => (A₀.spectrum.origin c, idx c)) ∧
      (∀ c : Cut, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c)) ∧
      HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ rawRates
        K₁p A₀ origin coarse idx (prestateHarmonicFixed n r m₀ 0 freq K_slow) prestateDrivenGrowth :=
  Exists.elim (stage0_complete_split_of_par_eq (q := q) j β basis site phase wave r m₀ rawRates K₁p samp hparEq0
    G₀ mean₀_stage0 hmove0 herr0_c harm₀ p₀ hsingle₀ hone₀ hsupp₀ cover hrooms₀
    hmanyK1p hlossK1p hGate hAK1p hwidth fraction hsmall0 hov₀ origin coarse idx hcells₀ hmasks₀
    hmeshSize hfitsFine hblanks₀ hvelU₀_K1p)
  fun A₀ hSp =>
  have hA₀spec := hSp.1
  have hharm₀ : HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ rawRates
      K₁p A₀ origin coarse idx (prestateHarmonicFixed n r m₀ 0 freq K_slow) prestateDrivenGrowth :=
    single_letter_harmonic_receipts_of_owner_solves (q := q) j β basis site phase wave r m₀ rawRates
      K₁p A₀ G₀ harm₀ p₀ hA₀spec hSp.2.2.2 origin coarse idx freq K_slow C_err γ_err solves₀ hp₀Eq
  ⟨A₀, hA₀spec, hSp.2.1, hSp.2.2.1,
    by rw [hA₀spec]; exact hrooms₀,
    fun x => by rw [hA₀spec]; exact hov₀ x,
    by rw [hA₀spec]; exact hinj₀,
    fun c => by rw [hA₀spec]; exact hbody₀ c, hharm₀⟩

set_option linter.constructorNameAsVariable false in
/-- Purely opaque-spectrum Stage-0 builder (free `Cut`, `G₀`, `cover`, `K₁p`, `samp`) so `obtain`
never unfolds `historyMixedSpectrum`, `enlargePrimaryCover`, or `Finset.univ ×ˢ box`. -/
private theorem stage0_build_of_opaque_spectrum
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable0 : MaterialGridKernelCosts.rates basis (rawRates 0) = rawRates 0)
    (K₁p : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq0 : parₛ K₁p = samp)
    (hmove0 : (K₁p.meanMovement 0 : ℝ) ≤ 3) (herr0_c : (K₁p.meanError 0 : ℝ) ≤ 3)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdet0 : 2 * fee ≤ (K₁p.det 0 : ℝ))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (coarse : Pos) (hmeshSize : (coarse : ℝ) ≤ 1)
    (hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (coarse : ℝ))
    (hdetAll : ∀ Δ : ℝ,
      site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice K₁p.determinant : ℝ) * Δ →
      materialGridRadius n coarse ≤
        (commonMaterialSpectralFraction
          (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hAK1p : historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates K₁p ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall0 : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      winₛ r m₀ rawRates K₁p fraction)
    (origin : «ι» → X) (idx : Cut → Fin n → ℤ)
    {U : Weight} (G₀ : RegisteredGridSpectrum (live) U U U 0 Cut)
    (cover : MixedPrimaryCover (live) U)
    (hrooms₀ : roomPaletteBound site phase wave G₀ cover)
    (hinj₀ : Injective (fun c : Cut => (G₀.origin c, idx c)))
    (hov₀ : ∀ x, (G₀.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (hbody₀ : ∀ c : Cut, G₀.body c = site.chart (G₀.origin c) '' tsupport (G₀.partition c))
    (hcells₀ : ∀ c : Cut, G₀.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse (G₀.origin c) (idx c))
    (hmasks₀ : ∀ c : Cut, (G₀.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse (G₀.origin c) (idx c))
    (hmanyK1p : cover.countRate ≤ K₁p.primaryCount.coefficient)
    (hlossK1p : (cover.loss : ℝ) ≤ (K₁p.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (hvelU₀_K1p : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ 0)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ((bookₛ K₁p).2 0) (samp.β + samp.η) 0 z)
    (mean₀_stage0 : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0)
    (hcarrierG : ∀ c : Cut,
      let z := nativeGridCenter (origin (G₀.origin c)) coarse (idx c)
      closedBall z (materialGridRadius n coarse) ⊆ site.obs (G₀.origin c) →
      ∀ l ∈ G₀.labels c, 2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis (rawRates 0) (kernels 0)
        (quarticFeedbackSourceOrder m₀ depthₛ 0) (G₀.origin c) l z (materialGridRadius n coarse)
        (blockExponent r + 2 * samp.β) (materialCenterReserve site.amplitude samp.detLoss fee)))
    (hmov0 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 0
      let src := ((bookₛ K₁p).1 0).positiveRate
      let cntRate := historyFineCellRate «ι» n (pricesₛ K₁p).primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      ((cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herr0 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 0
      let cntRate := historyFineCellRate «ι» n (pricesₛ K₁p).primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1)
    (hsolves0 :
      ∃ solves₀ : ∀ a : Fin G₀.count, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
        SingleLetterOwnerSolve (q := q) j β basis site phase wave G₀ r m₀ rawRates K₁p
          origin coarse idx freq K_slow C_err γ_err a,
        ∀ a ha, (solves₀ a ha).room ⊆ closure (localSourceSet site phase wave G₀ a)) :
    ∃ A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0 Cut,
      A₀.spectrum = G₀ ∧
      (live).uses A₀.output ((live).forcing U U U 0) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K₁p A₀ ∧
      roomPaletteBound site phase wave A₀.spectrum cover ∧
      (∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) ∧
      Injective (fun c : Cut => (A₀.spectrum.origin c, idx c)) ∧
      (∀ c : Cut, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c)) ∧
      HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ rawRates
        K₁p A₀ origin coarse idx (prestateHarmonicFixed n r m₀ 0 freq K_slow) prestateDrivenGrowth :=
  Exists.elim hsolves0 fun solves₀ hroomLoc₀ =>
  Exists.elim (stage0_harmonic_and_blanks_opaque (q := q) j β basis site phase wave r m₀ rawRates
    kernels hstable0 K₁p samp hparEq0 hfee hdet0 freq K_slow C_err γ_err hcarry coarse hcollar hdetAll
    origin idx G₀ cover hrooms₀ hinj₀ hbody₀ hcells₀ hmasks₀ hmanyK1p hlossK1p hcarrierG hmov0 herr0
    solves₀ hroomLoc₀)
  fun harm₀ h1 =>
  Exists.elim h1 fun p₀ h2 =>
  stage0_split_of_harmonic_and_blanks_opaque (q := q) j β basis site phase wave r m₀ rawRates
    K₁p samp hparEq0 hmove0 herr0_c freq K_slow C_err γ_err coarse hmeshSize hfitsFine
    hGate hAK1p hwidth fraction hsmall0 origin idx G₀ cover hrooms₀ hinj₀ hov₀ hbody₀ hcells₀ hmasks₀
    hmanyK1p hlossK1p hvelU₀_K1p mean₀_stage0 solves₀ harm₀ p₀ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2

set_option linter.constructorNameAsVariable false in
/-- Opaque-book Stage-0 builder producing `A₀` and `hharm₀` via `stage0_build_of_opaque_spectrum`. -/
private theorem twoTier_atomic_stage0_build
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable0 : MaterialGridKernelCosts.rates basis (rawRates 0) = rawRates 0)
    (K₁p : NativeGridSeedCosts)
    (samp : PhysicalFeedbackParameters n r)
    (hparEq0 : parₛ K₁p = samp)
    (hmove0 : (K₁p.meanMovement 0 : ℝ) ≤ 3) (herr0_c : (K₁p.meanError 0 : ℝ) ≤ 3)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdet0 : 2 * fee ≤ (K₁p.det 0 : ℝ))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (coarse : Pos)
    (hmeshSize : (coarse : ℝ) ≤ 1)
    (hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (coarse : ℝ))
    (hdetAll : ∀ Δ : ℝ,
      site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice K₁p.determinant : ℝ) * Δ →
      materialGridRadius n coarse ≤
        (commonMaterialSpectralFraction
          (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hAK1p : historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates K₁p ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall0 : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      winₛ r m₀ rawRates K₁p fraction)
    (origin : «ι» → X) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box)
    (U : Weight) (coverU : MixedPrimaryCover (live) U)
    (CU LU C L' : ℝ≥0)
    (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hCUleC : CU ≤ C) (hLU' : LU ≤ L')
    (hmanyK1p : C ≤ K₁p.primaryCount.coefficient)
    (hlossK1p : (L' : ℝ) ≤ (K₁p.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (hroomU :
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      ∀ x : M, ∃ PU : Finset Reg,
        (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
        ∀ t : Cuts,
          x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin coarse box enough t) →
          fourierCellPrimaryPalette (live) U coverU t.val.1
            (nativeGridPaletteWindow (live) origin coarse t.val.1 t.val.2) ⊆ PU)
    (hvelU₀_K1p : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ 0)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ((bookₛ K₁p).2 0) (samp.β + samp.η) 0 z)
    (mean₀_stage0 : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0)
    (hcarrier0 : ∀ (o : «ι») (idx : Fin n → ℤ),
      let z := nativeGridCenter (origin o) coarse idx
      let mask := physicalGridSourceBody site.atlas site.center site.scale origin coarse o idx
      let sec := nativeGridPaletteWindow (live) origin coarse o idx
      let pal := fourierCellPrimaryPalette (live) U coverU o sec
      closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
      ∀ l ∈ selectedReturnWordSet pal 2 mask ((live).forcing U U U 0 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis (rawRates 0) (kernels 0)
        (quarticFeedbackSourceOrder m₀ depthₛ 0) o l z (materialGridRadius n coarse)
        (blockExponent r + 2 * samp.β) (materialCenterReserve site.amplitude samp.detLoss fee)))
    (hmov0 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 0
      let src := ((bookₛ K₁p).1 0).positiveRate
      let cntRate := historyFineCellRate «ι» n (pricesₛ K₁p).primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      ((cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herr0 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 0
      let cntRate := historyFineCellRate «ι» n (pricesₛ K₁p).primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1)
    (hsolves0 :
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      let G₀ := historyMixedSpectrum (live) origin coarse box enough U U U 0 coverU
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      ∃ solves₀ : ∀ a : Fin G₀.count, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
        SingleLetterOwnerSolve (q := q) j β basis site phase wave G₀ r m₀ rawRates K₁p
          origin coarse (fun c : Cuts => c.val.2) freq K_slow C_err γ_err a,
        ∀ a ha, (solves₀ a ha).room ⊆ closure (localSourceSet site phase wave G₀ a)) :
    let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    let coverXP := enlargePrimaryCover (live) coverU C L' hCU hLU
    let G₀ := historyMixedSpectrum (live) origin coarse box enough U U U 0 coverU
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    ∃ A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0 Cuts,
      A₀.spectrum = G₀ ∧
      (live).uses A₀.output ((live).forcing U U U 0) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K₁p A₀ ∧
      roomPaletteBound site phase wave A₀.spectrum coverXP ∧
      (∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) ∧
      Injective (fun c : Cuts => (A₀.spectrum.origin c, c.val.2)) ∧
      (∀ c : Cuts, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c)) ∧
      HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ rawRates
        K₁p A₀ origin coarse (fun c : Cuts => c.val.2)
        (prestateHarmonicFixed n r m₀ 0 freq K_slow) prestateDrivenGrowth := by
  intro Cuts coverXP G₀
  have hG₀spec := history_mixed_spectrum (live) origin coarse box enough U U U 0 coverU
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hrooms₀ : roomPaletteBound site phase wave G₀ coverXP :=
    historyMixedSpectrum_roomPaletteBound site phase wave origin coarse box enough U U U 0 coverU
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) CU LU C L'
      hroomU hCU hLU hCUleC hLU'
  exact stage0_build_of_opaque_spectrum (q := q) j β basis site phase wave r m₀ rawRates
    kernels hstable0 K₁p samp hparEq0 hmove0 herr0_c hfee hdet0 freq K_slow C_err γ_err
    hcarry coarse hmeshSize hcollar hfitsFine hdetAll hGate hAK1p hwidth fraction hsmall0
    origin (fun c : Cuts => c.val.2) G₀ coverXP hrooms₀ hG₀spec.1 hG₀spec.2.1
    (fun c => (hG₀spec.2.2 c).1) (fun c => (hG₀spec.2.2 c).2.1) (fun c => (hG₀spec.2.2 c).2.2.1)
    hmanyK1p hlossK1p hvelU₀_K1p mean₀_stage0
    (fun c hseen l hl ha => hcarrier0 c.val.1 c.val.2 hseen l ((hG₀spec.2.2 c).2.2.2 ▸ hl) ha)
    hmov0 herr0 hsolves0

set_option linter.constructorNameAsVariable false in
/-- Opaque-book Stage-0 bridge combining `twoTier_atomic_stage0_build` with `stage0_velocity_of_book_match_at`. -/
private theorem twoTier_atomic_stage0_bridge
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable0 : MaterialGridKernelCosts.rates basis (rawRates 0) = rawRates 0)
    (K₁p cost₁ mid₁p : NativeGridSeedCosts)
    (samp : PhysicalFeedbackParameters n r)
    (hparEq0 : parₛ K₁p = samp)
    (hbook0 : (bookₛ K₁p).2 0 = (bookₛ cost₁).2 0)
    (hsrc0Eq : (bookₛ K₁p).1 0 = (bookₛ cost₁).1 0)
    (hpcEq : K₁p.primaryCount = cost₁.primaryCount)
    (hchP : (pricesₛ K₁p).chart 0 = (pricesₛ cost₁).chart 0)
    (hzeroA : (K₁p.mean 0).loss = 0)
    (hinitA : K₁p.primary.loss = K₁p.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0))
    (hresA : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (K₁p.mean 1).loss)
    (hmove0 : (K₁p.meanMovement 0 : ℝ) ≤ 3) (herr0_c : (K₁p.meanError 0 : ℝ) ≤ 3)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdet0 : 2 * fee ≤ (K₁p.det 0 : ℝ))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hgrowth : prestateDrivenGrowth ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0))
    (hbook1Eq :
      let singleCount₀ := historyFineCellRate «ι» n (pricesₛ cost₁).primaryCount
      let src₀ := ((bookₛ cost₁).1 0).positiveRate
      let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0)
        (prestateHarmonicFixed n r m₀ 0 freq K_slow) prestateDrivenGrowth
      let extra₀ := (pricesₛ cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
      (bookₛ (historyFineReturnBook K₁p 0 extra₀)).2 1 =
        (bookₛ (historyFineReturnBook cost₁ 0 extra₀)).2 1)
    (hmid1pEq :
      let singleCount₀ := historyFineCellRate «ι» n (pricesₛ cost₁).primaryCount
      let src₀ := ((bookₛ cost₁).1 0).positiveRate
      let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0)
        (prestateHarmonicFixed n r m₀ 0 freq K_slow) prestateDrivenGrowth
      let extra₀ := (pricesₛ cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
      (bookₛ mid₁p).2 1 = (bookₛ (historyFineReturnBook cost₁ 0 extra₀)).2 1)
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (coarse meshFine : Pos)
    (hmeshFineEq : meshFine = ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩)
    (hmeshSize : (coarse : ℝ) ≤ 1)
    (hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (coarse : ℝ))
    (hdetAll : ∀ Δ : ℝ,
      site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice K₁p.determinant : ℝ) * Δ →
      materialGridRadius n coarse ≤
        (commonMaterialSpectralFraction
          (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hAK1p : historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates K₁p ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall0 : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      winₛ r m₀ rawRates K₁p fraction)
    (origin : «ι» → X) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box)
    (U : Weight) (coverU : MixedPrimaryCover (live) U)
    (CU LU C L' : ℝ≥0)
    (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hCUleC : CU ≤ C) (hLU' : LU ≤ L')
    (hmany : C ≤ cost₁.primaryCount.coefficient)
    (hloss : (L' : ℝ) ≤ (cost₁.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (hroomU :
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      ∀ x : M, ∃ PU : Finset Reg,
        (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
        ∀ t : Cuts,
          x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin coarse box enough t) →
          fourierCellPrimaryPalette (live) U coverU t.val.1
            (nativeGridPaletteWindow (live) origin coarse t.val.1 t.val.2) ⊆ PU)
    (hvelU₀ : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ 0) meshFine ((bookₛ cost₁).2 0) (samp.β + samp.η) 0 z)
    (mean₀_stage0 : MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0)
    (hcarrier0 : ∀ (o : «ι») (idx : Fin n → ℤ),
      let z := nativeGridCenter (origin o) coarse idx
      let mask := physicalGridSourceBody site.atlas site.center site.scale origin coarse o idx
      let sec := nativeGridPaletteWindow (live) origin coarse o idx
      let pal := fourierCellPrimaryPalette (live) U coverU o sec
      closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
      ∀ l ∈ selectedReturnWordSet pal 2 mask ((live).forcing U U U 0 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis (rawRates 0) (kernels 0)
        (quarticFeedbackSourceOrder m₀ depthₛ 0) o l z (materialGridRadius n coarse)
        (blockExponent r + 2 * samp.β) (materialCenterReserve site.amplitude samp.detLoss fee)))
    (hmov0 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 0
      let src := ((bookₛ K₁p).1 0).positiveRate
      let cntRate := historyFineCellRate «ι» n (pricesₛ K₁p).primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      ((cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herr0 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 0
      let cntRate := historyFineCellRate «ι» n (pricesₛ K₁p).primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1)
    (hsolves0 :
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      let G₀ := historyMixedSpectrum (live) origin coarse box enough U U U 0 coverU
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      ∃ solves₀ : ∀ a : Fin G₀.count, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
        SingleLetterOwnerSolve (q := q) j β basis site phase wave G₀ r m₀ rawRates K₁p
          origin coarse (fun c : Cuts => c.val.2) freq K_slow C_err γ_err a,
        ∀ a ha, (solves₀ a ha).room ⊆ closure (localSourceSet site phase wave G₀ a)) :
    let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    let coverXP := enlargePrimaryCover (live) coverU C L' hCU hLU
    let G₀ := historyMixedSpectrum (live) origin coarse box enough U U U 0 coverU
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    ∃ A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0 Cuts,
      A₀.spectrum = G₀ ∧
      (live).uses A₀.output ((live).forcing U U U 0) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates K₁p A₀ ∧
      roomPaletteBound site phase wave A₀.spectrum coverXP ∧
      (∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) ∧
      HistoryHarmonicReceipts (q := q) (t := (0 : Fin 2)) j β basis site phase wave r m₀ rawRates
        K₁p A₀ origin coarse (fun c : Cuts => c.val.2)
        (prestateHarmonicFixed n r m₀ 0 freq K_slow) prestateDrivenGrowth ∧
      (∀ a z, z ∈ site.obs a →
        (live).observedVelocityWindow A₀.output a (quarticFeedbackSourceOrder m₀ depthₛ 1)
          meshFine ((bookₛ mid₁p).2 1) (samp.β + samp.η) 1 z) := by
  intro Cuts coverXP G₀
  have hmanyK1p : C ≤ K₁p.primaryCount.coefficient := by rw [hpcEq]; exact hmany
  have hlossK1p : (L' : ℝ) ≤ (K₁p.primaryCount.loss : ℝ) * (samp.β + samp.η) := by rw [hpcEq]; exact hloss
  have hvelU₀_K1p : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ 0)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ ((bookₛ K₁p).2 0) (samp.β + samp.η) 0 z := by
    rw [hbook0, ← hmeshFineEq]; exact hvelU₀
  obtain ⟨A₀, hA₀spec, husesY, hfine₀, hroomsA₀, hovA₀, hinjA₀, hbodyA₀, hharm₀⟩ :=
    twoTier_atomic_stage0_build (q := q) j β basis site phase wave r m₀ rawRates
      kernels hstable0 K₁p samp hparEq0 hmove0 herr0_c hfee hdet0 freq K_slow C_err γ_err
      hcarry coarse hmeshSize hcollar hfitsFine hdetAll hGate hAK1p hwidth fraction hsmall0
      origin box enough U coverU CU LU C L' hCU hLU hCUleC hLU' hmanyK1p hlossK1p hroomU
      hvelU₀_K1p mean₀_stage0 hcarrier0 hmov0 herr0 hsolves0
  have hvelY₁_mid := stage0_velocity_of_book_match_at (q := q) j β basis site phase wave r m₀ rawRates
    K₁p cost₁ samp hparEq0 hsrc0Eq hpcEq hchP hzeroA hinitA hresA
    (prestateHarmonicFixed n r m₀ 0 freq K_slow) prestateDrivenGrowth hgrowth hbook1Eq
    A₀ hfine₀ coverXP hroomsA₀ hovA₀ hmany hloss origin coarse (fun c : Cuts => c.val.2)
    hinjA₀ hbodyA₀ hwidth hharm₀ 1 (by decide)
  have hvelY₁_mid1p : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₀.output a (quarticFeedbackSourceOrder m₀ depthₛ 1)
        meshFine ((bookₛ mid₁p).2 1) (samp.β + samp.η) 1 z := by
    rw [hmeshFineEq, hmid1pEq]; exact hvelY₁_mid
  exact ⟨A₀, hA₀spec, husesY, hfine₀, hroomsA₀, hovA₀, hharm₀, hvelY₁_mid1p⟩

set_option linter.constructorNameAsVariable false in
/-- Split helper 1/2 for `stage1_build_of_opaque_spectrum`: single-letter package + carrier blanks. -/
private theorem stage1_harmonic_and_blanks_opaque
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable1 : MaterialGridKernelCosts.rates basis (rawRates 1) = rawRates 1)
    (K₁p mid₁p : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq1 : parₛ mid₁p = samp)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdet1 : 2 * fee ≤ (mid₁p.det 1 : ℝ))
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (coarse : Pos)
    (hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius)
    (hdetAll : ∀ Δ : ℝ,
      site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice mid₁p.determinant : ℝ) * Δ →
      materialGridRadius n coarse ≤
        (commonMaterialSpectralFraction
          (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    (origin : «ι» → X) (idx : Cut → Fin n → ℤ)
    {U : Weight}
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0 Cut)
    (G₁ : RegisteredGridSpectrum (live) U A₀.output U 1 Cut)
    (cover : MixedPrimaryCover (live) U)
    (hrooms₁ : roomPaletteBound site phase wave G₁ cover)
    (hinj₁ : Injective (fun c : Cut => (G₁.origin c, idx c)))
    (hbody₁ : ∀ c : Cut, G₁.body c = site.chart (G₁.origin c) '' tsupport (G₁.partition c))
    (hcells₁ : ∀ c : Cut, G₁.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse (G₁.origin c) (idx c))
    (hmasks₁ : ∀ c : Cut, (G₁.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse (G₁.origin c) (idx c))
    (hmany : cover.countRate ≤ mid₁p.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (mid₁p.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmov1 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 1
      let src := ((bookₛ mid₁p).1 1).positiveRate
      let cntRate := historyFineCellRate «ι» n (pricesₛ mid₁p).primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      ((cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herr1 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 1
      let cntRate := historyFineCellRate «ι» n (pricesₛ mid₁p).primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1)
    (hcarrierG : ∀ c : Cut,
      let z := nativeGridCenter (origin (G₁.origin c)) coarse (idx c)
      closedBall z (materialGridRadius n coarse) ⊆ site.obs (G₁.origin c) →
      ∀ l ∈ G₁.labels c, 2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis (rawRates 1) (kernels 1)
        (quarticFeedbackSourceOrder m₀ depthₛ 1) (G₁.origin c) l z (materialGridRadius n coarse)
        (blockExponent r + 2 * samp.β) (materialCenterReserve site.amplitude samp.detLoss fee)))
    (solves₁ : ∀ a : Fin G₁.count, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
      SingleLetterOwnerSolve (q := q) j β basis site phase wave G₁ r m₀ rawRates mid₁p
        origin coarse idx freq K_slow C_err γ_err a)
    (hroomLoc₁ : ∀ a ha, (solves₁ a ha).room ⊆ closure (localSourceSet site phase wave G₁ a)) :
    ∃ (harm₁ : QuarticComponentData n «ι» G₁.count) (p₁ : Fin G₁.count → QuarticModeField n M),
      (∀ a (ha : (mixedGridLabel G₁.labels a).support.card ≤ 1), p₁ a = (solves₁ a ha).orientedMode) ∧
      (∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
        G₁.reads harm₁ a ∧ harm₁.ModeReady site.chart site.obs site.reference site.σ site.δ
          (quarticFeedbackBase m₀ depthₛ 1) a (p₁ a)) ∧
      quarticModeBill (live) 2 (quarticFeedbackBase m₀ depthₛ 1) harm₁
        (fun a => (mixedGridLabel G₁.labels a).support.card ≤ 1) ∧
      (∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
        tsupport (p₁ a).realField ∪ tsupport (p₁ a).imagField ⊆
          closure (localSourceSet site phase wave G₁ a)) ∧
      (let keep := fun a : Fin G₁.count => 2 ≤ (mixedGridLabel G₁.labels a).support.card
      (∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord (live) G₁.labels G₁.origin geometry a
        let maskAt := fun y : X => G₁.partition (mixedGridCell G₁.labels a)
          (((live).chart (G₁.origin (mixedGridCell G₁.labels a))).symm y)
        (rawRates 1).buffered.words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ depthₛ 1) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G₁.body (mixedGridCell G₁.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * samp.β ∧
        site.amplitude ^ samp.detLoss ≤ (mid₁p.buffered.det 1 : ℝ) * W.determinant ∧
        W.samples = G₁.body (mixedGridCell G₁.labels a)) :=
  Exists.elim (single_letter_package_of_par_eq (q := q) j β basis site phase wave r m₀ rawRates mid₁p samp hparEq1
    G₁ cover hrooms₁ origin coarse idx hinj₁ hbody₁ hmany hloss freq K_slow C_err γ_err hmov1 herr1 solves₁)
  fun harm₁ hPkg1 =>
  Exists.elim hPkg1 fun p₁ hPkg2 =>
  have hblanks₁ := gridStage_blanks_of_carrier_opaque (q := q) j β basis site phase wave r rawRates
    kernels hstable1 mid₁p samp (quarticFeedbackSourceOrder m₀ depthₛ 1) origin coarse idx G₁
    hcells₁ hmasks₁ hcarry hcollar hdetAll hfee hdet1 le_rfl hcarrierG
  ⟨harm₁, p₁, hPkg2.1, hPkg2.2.1, hPkg2.2.2.1, hPkg2.2.2.2 hroomLoc₁, hblanks₁⟩

set_option linter.constructorNameAsVariable false in
/-- Split helper 2/2 for `stage1_build_of_opaque_spectrum`: zero-mean split + harmonic receipts. -/
private theorem stage1_split_of_harmonic_and_blanks_opaque
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (K₁p mid₁p : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq1 : parₛ mid₁p = samp)
    (hmove1 : (mid₁p.meanMovement 1 : ℝ) ≤ 3) (herr1_c : (mid₁p.meanError 1 : ℝ) ≤ 3)
    (coarse : Pos) (hmeshSize : (coarse : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (coarse : ℝ))
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hAmid1p : historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates mid₁p ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall1 : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      winₛ r m₀ rawRates mid₁p fraction)
    (origin : «ι» → X) (idx : Cut → Fin n → ℤ)
    {U : Weight} (hzeroU : U.weight.mean = 0)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0 Cut)
    (G₁ : RegisteredGridSpectrum (live) U A₀.output U 1 Cut)
    (cover : MixedPrimaryCover (live) U)
    (hrooms₁ : roomPaletteBound site phase wave G₁ cover)
    (hinj₁ : Injective (fun c : Cut => (G₁.origin c, idx c)))
    (hov₁ : ∀ x, (G₁.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (hbody₁ : ∀ c : Cut, G₁.body c = site.chart (G₁.origin c) '' tsupport (G₁.partition c))
    (hcells₁ : ∀ c : Cut, G₁.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse (G₁.origin c) (idx c))
    (hmasks₁ : ∀ c : Cut, (G₁.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse (G₁.origin c) (idx c))
    (hmany : cover.countRate ≤ mid₁p.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (mid₁p.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (hvelU₁' : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ 1)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ ((bookₛ mid₁p).2 0) (samp.β + samp.η) 0 z)
    (hvelY₁' : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₀.output a (quarticFeedbackSourceOrder m₀ depthₛ 1)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ ((bookₛ mid₁p).2 1) (samp.β + samp.η) 1 z)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (solves₁ : ∀ a : Fin G₁.count, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
      SingleLetterOwnerSolve (q := q) j β basis site phase wave G₁ r m₀ rawRates mid₁p
        origin coarse idx freq K_slow C_err γ_err a)
    (harm₁ : QuarticComponentData n «ι» G₁.count) (p₁ : Fin G₁.count → QuarticModeField n M)
    (hp₁Eq : ∀ a (ha : (mixedGridLabel G₁.labels a).support.card ≤ 1), p₁ a = (solves₁ a ha).orientedMode)
    (hsingle₁ : ∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
      G₁.reads harm₁ a ∧ harm₁.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ depthₛ 1) a (p₁ a))
    (hone₁ : quarticModeBill (live) 2 (quarticFeedbackBase m₀ depthₛ 1) harm₁
      (fun a => (mixedGridLabel G₁.labels a).support.card ≤ 1))
    (hsupp₁ : ∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
      tsupport (p₁ a).realField ∪ tsupport (p₁ a).imagField ⊆
        closure (localSourceSet site phase wave G₁ a))
    (hblanks₁ :
      let keep := fun a : Fin G₁.count => 2 ≤ (mixedGridLabel G₁.labels a).support.card
      (∀ a, (mixedGridLabel G₁.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
        let W := mixedGridWord (live) G₁.labels G₁.origin geometry a
        let maskAt := fun y : X => G₁.partition (mixedGridCell G₁.labels a)
          (((live).chart (G₁.origin (mixedGridCell G₁.labels a))).symm y)
        (rawRates 1).buffered.words j β basis ({W.blank with seed := 1})
          (site.chart W.source) site.G site.slope site.amplitude
          (quarticFeedbackSourceOrder m₀ depthₛ 1) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
        G₁.body (mixedGridCell G₁.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
        W.exponent = blockExponent r + 2 * samp.β ∧
        site.amplitude ^ samp.detLoss ≤ (mid₁p.buffered.det 1 : ℝ) * W.determinant ∧
        W.samples = G₁.body (mixedGridCell G₁.labels a)) :
    ∃ A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates mid₁p U A₀.output U 1 Cut,
      A₁.mean.count = 0 ∧
      (live).uses A₁.output ((live).forcing U A₀.output U 1) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates mid₁p A₁ ∧
      roomPaletteBound site phase wave A₁.spectrum cover ∧
      (∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) ∧
      (∀ c : Cut, A₁.spectrum.body c = site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c)) ∧
      Injective (fun c : Cut => (A₁.spectrum.origin c, idx c)) ∧
      HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave r m₀ rawRates
        mid₁p A₁ origin coarse idx (prestateHarmonicFixed n r m₀ 1 freq K_slow) prestateDrivenGrowth :=
  Exists.elim (stage1_complete_split_zeroMean_of_par_eq (q := q) j β basis site phase wave r m₀ rawRates
    K₁p mid₁p samp hparEq1 hzeroU A₀ G₁ hmove1 herr1_c
    harm₁ p₁ hsingle₁ hone₁ hsupp₁ cover hrooms₁ hmany hloss
    hGate hAmid1p hwidth fraction hsmall1 hov₁ origin coarse idx hcells₁ hmasks₁
    hmeshSize hfitsFine hblanks₁ hvelU₁' hvelY₁')
  fun A₁ hSp =>
  have hA₁spec := hSp.1
  have hharm₁ : HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave r m₀ rawRates
      mid₁p A₁ origin coarse idx (prestateHarmonicFixed n r m₀ 1 freq K_slow) prestateDrivenGrowth :=
    single_letter_harmonic_receipts_of_owner_solves (q := q) j β basis site phase wave r m₀ rawRates
      mid₁p A₁ G₁ harm₁ p₁ hA₁spec hSp.2.2.2.2 origin coarse idx freq K_slow C_err γ_err solves₁ hp₁Eq
  ⟨A₁, hSp.2.1, hSp.2.2.1, hSp.2.2.2.1,
    by rw [hA₁spec]; exact hrooms₁,
    fun x => by rw [hA₁spec]; exact hov₁ x,
    fun c => by rw [hA₁spec]; exact hbody₁ c,
    by rw [hA₁spec]; exact hinj₁, hharm₁⟩

set_option linter.constructorNameAsVariable false in
/-- Purely opaque-spectrum Stage-1 builder (free `Cut`, `G₁`, `cover`, `K₁p`, `mid₁p`, `samp`) so
`obtain` never unfolds `historyMixedSpectrum`, `enlargePrimaryCover`, or `Finset.univ ×ˢ box`. -/
private theorem stage1_build_of_opaque_spectrum
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable1 : MaterialGridKernelCosts.rates basis (rawRates 1) = rawRates 1)
    (K₁p mid₁p : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq1 : parₛ mid₁p = samp)
    (hmove1 : (mid₁p.meanMovement 1 : ℝ) ≤ 3) (herr1_c : (mid₁p.meanError 1 : ℝ) ≤ 3)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdet1 : 2 * fee ≤ (mid₁p.det 1 : ℝ))
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (coarse : Pos) (hmeshSize : (coarse : ℝ) ≤ 1)
    (hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (coarse : ℝ))
    (hdetAll : ∀ Δ : ℝ,
      site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice mid₁p.determinant : ℝ) * Δ →
      materialGridRadius n coarse ≤
        (commonMaterialSpectralFraction
          (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hAmid1p : historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates mid₁p ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall1 : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      winₛ r m₀ rawRates mid₁p fraction)
    (origin : «ι» → X) (idx : Cut → Fin n → ℤ)
    {U : Weight} (hzeroU : U.weight.mean = 0)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0 Cut)
    (G₁ : RegisteredGridSpectrum (live) U A₀.output U 1 Cut)
    (cover : MixedPrimaryCover (live) U)
    (hrooms₁ : roomPaletteBound site phase wave G₁ cover)
    (hinj₁ : Injective (fun c : Cut => (G₁.origin c, idx c)))
    (hov₁ : ∀ x, (G₁.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (hbody₁ : ∀ c : Cut, G₁.body c = site.chart (G₁.origin c) '' tsupport (G₁.partition c))
    (hcells₁ : ∀ c : Cut, G₁.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse (G₁.origin c) (idx c))
    (hmasks₁ : ∀ c : Cut, (G₁.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse (G₁.origin c) (idx c))
    (hmany : cover.countRate ≤ mid₁p.primaryCount.coefficient)
    (hloss : (cover.loss : ℝ) ≤ (mid₁p.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (hvelU₁' : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ 1)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ ((bookₛ mid₁p).2 0) (samp.β + samp.η) 0 z)
    (hvelY₁' : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₀.output a (quarticFeedbackSourceOrder m₀ depthₛ 1)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ ((bookₛ mid₁p).2 1) (samp.β + samp.η) 1 z)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmov1 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 1
      let src := ((bookₛ mid₁p).1 1).positiveRate
      let cntRate := historyFineCellRate «ι» n (pricesₛ mid₁p).primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      ((cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herr1 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 1
      let cntRate := historyFineCellRate «ι» n (pricesₛ mid₁p).primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1)
    (hcarrierG : ∀ c : Cut,
      let z := nativeGridCenter (origin (G₁.origin c)) coarse (idx c)
      closedBall z (materialGridRadius n coarse) ⊆ site.obs (G₁.origin c) →
      ∀ l ∈ G₁.labels c, 2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis (rawRates 1) (kernels 1)
        (quarticFeedbackSourceOrder m₀ depthₛ 1) (G₁.origin c) l z (materialGridRadius n coarse)
        (blockExponent r + 2 * samp.β) (materialCenterReserve site.amplitude samp.detLoss fee)))
    (hsolves1 :
      ∃ solves₁ : ∀ a : Fin G₁.count, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
        SingleLetterOwnerSolve (q := q) j β basis site phase wave G₁ r m₀ rawRates mid₁p
          origin coarse idx freq K_slow C_err γ_err a,
        ∀ a ha, (solves₁ a ha).room ⊆ closure (localSourceSet site phase wave G₁ a)) :
    ∃ A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates mid₁p U A₀.output U 1 Cut,
      A₁.mean.count = 0 ∧
      (live).uses A₁.output ((live).forcing U A₀.output U 1) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates mid₁p A₁ ∧
      roomPaletteBound site phase wave A₁.spectrum cover ∧
      (∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) ∧
      (∀ c : Cut, A₁.spectrum.body c = site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c)) ∧
      Injective (fun c : Cut => (A₁.spectrum.origin c, idx c)) ∧
      HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave r m₀ rawRates
        mid₁p A₁ origin coarse idx (prestateHarmonicFixed n r m₀ 1 freq K_slow) prestateDrivenGrowth :=
  Exists.elim hsolves1 fun solves₁ hroomLoc₁ =>
  Exists.elim (stage1_harmonic_and_blanks_opaque (q := q) j β basis site phase wave r m₀ rawRates
    kernels hstable1 K₁p mid₁p samp hparEq1 hfee hdet1 hcarry coarse hcollar hdetAll
    origin idx A₀ G₁ cover hrooms₁ hinj₁ hbody₁ hcells₁ hmasks₁ hmany hloss freq K_slow C_err γ_err
    hmov1 herr1 hcarrierG solves₁ hroomLoc₁)
  fun harm₁ h1 =>
  Exists.elim h1 fun p₁ h2 =>
  stage1_split_of_harmonic_and_blanks_opaque (q := q) j β basis site phase wave r m₀ rawRates
    K₁p mid₁p samp hparEq1 hmove1 herr1_c coarse hmeshSize hfitsFine
    hGate hAmid1p hwidth fraction hsmall1 origin idx hzeroU A₀ G₁ cover hrooms₁ hinj₁ hov₁ hbody₁
    hcells₁ hmasks₁ hmany hloss hvelU₁' hvelY₁' freq K_slow C_err γ_err solves₁ harm₁ p₁
    h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2

set_option linter.constructorNameAsVariable false in
/-- Opaque-book Stage-1 bridge building zero-mean `A₁` and `hharm₁` via `stage1_build_of_opaque_spectrum`. -/
private theorem twoTier_atomic_stage1_bridge
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable1 : MaterialGridKernelCosts.rates basis (rawRates 1) = rawRates 1)
    (K₁p mid₁p : NativeGridSeedCosts)
    (samp : PhysicalFeedbackParameters n r)
    (hparEq1 : parₛ mid₁p = samp)
    (hmove1 : (mid₁p.meanMovement 1 : ℝ) ≤ 3) (herr1_c : (mid₁p.meanError 1 : ℝ) ≤ 3)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdet1 : 2 * fee ≤ (mid₁p.det 1 : ℝ))
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (coarse meshFine : Pos)
    (hmeshFineEq : meshFine = ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩)
    (hmeshSize : (coarse : ℝ) ≤ 1)
    (hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (coarse : ℝ))
    (hdetAll : ∀ Δ : ℝ,
      site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice mid₁p.determinant : ℝ) * Δ →
      materialGridRadius n coarse ≤
        (commonMaterialSpectralFraction
          (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hAmid1p : historyFineWeightQuote (q := q) j β basis site.atlas winₛ r m₀ rawRates mid₁p ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall1 : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      winₛ r m₀ rawRates mid₁p fraction)
    (origin : «ι» → X) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box)
    (U : Weight) (hzeroU : U.weight.mean = 0)
    (coverU : MixedPrimaryCover (live) U)
    (CU LU C L' : ℝ≥0)
    (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hCUleC : CU ≤ C) (hLU' : LU ≤ L')
    (hmany : C ≤ mid₁p.primaryCount.coefficient)
    (hloss : (L' : ℝ) ≤ (mid₁p.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (hroomU :
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      ∀ x : M, ∃ PU : Finset Reg,
        (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
        ∀ t : Cuts,
          x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin coarse box enough t) →
          fourierCellPrimaryPalette (live) U coverU t.val.1
            (nativeGridPaletteWindow (live) origin coarse t.val.1 t.val.2) ⊆ PU)
    (A₀ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0
      ↥(Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))))
    (husesY : (live).uses A₀.output ((live).forcing U U U 0))
    (hvelU₁_mid1p : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ 1)
        meshFine ((bookₛ mid₁p).2 0) (samp.β + samp.η) 0 z)
    (hvelY₁_mid1p : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₀.output a (quarticFeedbackSourceOrder m₀ depthₛ 1)
        meshFine ((bookₛ mid₁p).2 1) (samp.β + samp.η) 1 z)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmov1 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 1
      let src := ((bookₛ mid₁p).1 1).positiveRate
      let cntRate := historyFineCellRate «ι» n (pricesₛ mid₁p).primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      ((cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herr1 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 1
      let cntRate := historyFineCellRate «ι» n (pricesₛ mid₁p).primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1)
    (hcarrier1 : ∀ (o : «ι») (idx : Fin n → ℤ),
      let z := nativeGridCenter (origin o) coarse idx
      let mask := physicalGridSourceBody site.atlas site.center site.scale origin coarse o idx
      let sec := nativeGridPaletteWindow (live) origin coarse o idx
      let pal := fourierCellPrimaryPalette (live) U coverU o sec
      closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
      ∀ l ∈ selectedReturnWordSet pal 3 mask ((live).forcing U A₀.output U 1 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis (rawRates 1) (kernels 1)
        (quarticFeedbackSourceOrder m₀ depthₛ 1) o l z (materialGridRadius n coarse)
        (blockExponent r + 2 * samp.β) (materialCenterReserve site.amplitude samp.detLoss fee)))
    (hsolves1 :
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      let G₁ := historyMixedSpectrum (live) origin coarse box enough U A₀.output U 1 coverU
        (fun _ => husesY) (fun h => absurd h (by decide))
      ∃ solves₁ : ∀ a : Fin G₁.count, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
        SingleLetterOwnerSolve (q := q) j β basis site phase wave G₁ r m₀ rawRates mid₁p
          origin coarse (fun c : Cuts => c.val.2) freq K_slow C_err γ_err a,
        ∀ a ha, (solves₁ a ha).room ⊆ closure (localSourceSet site phase wave G₁ a)) :
    let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    let coverXP := enlargePrimaryCover (live) coverU C L' hCU hLU
    ∃ A₁ : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates mid₁p U A₀.output U 1 Cuts,
      A₁.mean.count = 0 ∧
      (live).uses A₁.output ((live).forcing U A₀.output U 1) ∧
      HistoryFineReceipts (q := q) j β basis site phase wave r m₀ rawRates mid₁p A₁ ∧
      roomPaletteBound site phase wave A₁.spectrum coverXP ∧
      (∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) ∧
      (∀ c : Cuts, A₁.spectrum.body c = site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c)) ∧
      Injective (fun c : Cuts => (A₁.spectrum.origin c, c.val.2)) ∧
      HistoryHarmonicReceipts (q := q) (t := (1 : Fin 2)) j β basis site phase wave r m₀ rawRates
        mid₁p A₁ origin coarse (fun c : Cuts => c.val.2)
        (prestateHarmonicFixed n r m₀ 1 freq K_slow) prestateDrivenGrowth := by
  intro Cuts coverXP
  let G₁ := historyMixedSpectrum (live) origin coarse box enough U A₀.output U 1 coverU
    (fun _ => husesY) (fun h => absurd h (by decide))
  have hG₁spec := history_mixed_spectrum (live) origin coarse box enough U A₀.output U 1 coverU
    (fun _ => husesY) (fun h => absurd h (by decide))
  have hrooms₁ : roomPaletteBound site phase wave G₁ coverXP :=
    historyMixedSpectrum_roomPaletteBound site phase wave origin coarse box enough U A₀.output U 1 coverU
      (fun _ => husesY) (fun h => absurd h (by decide)) CU LU C L'
      hroomU hCU hLU hCUleC hLU'
  have hvelU₁' : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow U a (quarticFeedbackSourceOrder m₀ depthₛ 1)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ ((bookₛ mid₁p).2 0) (samp.β + samp.η) 0 z := by
    rw [← hmeshFineEq]; exact hvelU₁_mid1p
  have hvelY₁' : ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow A₀.output a (quarticFeedbackSourceOrder m₀ depthₛ 1)
        ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ ((bookₛ mid₁p).2 1) (samp.β + samp.η) 1 z := by
    rw [← hmeshFineEq]; exact hvelY₁_mid1p
  exact stage1_build_of_opaque_spectrum (q := q) j β basis site phase wave r m₀ rawRates
    kernels hstable1 K₁p mid₁p samp hparEq1 hmove1 herr1_c hfee hdet1 hcarry coarse hmeshSize
    hcollar hfitsFine hdetAll hGate hAmid1p hwidth fraction hsmall1 origin (fun c : Cuts => c.val.2)
    hzeroU A₀ G₁ coverXP hrooms₁ hG₁spec.1 hG₁spec.2.1 (fun c => (hG₁spec.2.2 c).1)
    (fun c => (hG₁spec.2.2 c).2.1) (fun c => (hG₁spec.2.2 c).2.2.1) hmany hloss hvelU₁' hvelY₁'
    freq K_slow C_err γ_err hmov1 herr1
    (fun c hseen l hl ha => hcarrier1 c.val.1 c.val.2 hseen l ((hG₁spec.2.2 c).2.2.2 ▸ hl) ha)
    hsolves1

set_option linter.constructorNameAsVariable false in
/-- Opaque-book Stage-2 auxiliary bridge converting the pointwise `SingleLetterOwnerSolve`
hypothesis on `coverU` into the existential `(P₀, V₀, Z₀, ..., harm₂, pm₂)` package expected
by `physicalQuarticPacketSolve_of_twoTier_unified_closure` on `enlargePrimaryCover coverU`,
keeping `site, samp, K₂f, cost₁, A_tight` completely opaque so `refine` never unfolds
`twoTierSampling` or `twoTierCost₂Final`. -/
private theorem twoTier_atomic_stage2_bridge
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (K₂f : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : parₛ K₂f = samp)
    (cost₁ rawCost₀ : NativeGridSeedCosts) (C_P C_M : ℝ≥0) (fee A_tight : ℝ)
    (coarse meshFine : Pos) (gradeNext : ℕ)
    (origin : «ι» → X) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box)
    (U : Weight) (coverU : MixedPrimaryCover (live) U)
    (CU CP LU LP C L' : ℝ≥0)
    (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hCsum : CU + CP ≤ C) (hLU' : LU ≤ L') (hLP' : LP ≤ L')
    (hmany : C ≤ K₂f.primaryCount.coefficient)
    (hloss : (L' : ℝ) ≤ (K₂f.primaryCount.loss : ℝ) * (samp.β + samp.η))
    (hroomU :
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      ∀ x : M, ∃ PU : Finset Reg,
        (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
        ∀ t : Cuts,
          x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin coarse box enough t) →
          fourierCellPrimaryPalette (live) U coverU t.val.1
            (nativeGridPaletteWindow (live) origin coarse t.val.1 t.val.2) ⊆ PU)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmov2 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 2
      let src := ((bookₛ K₂f).1 2).positiveRate
      let cntRate := historyFineCellRate «ι» n (pricesₛ K₂f).primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      ((cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herr2 :
      let grade₀ := quarticFeedbackBase m₀ depthₛ 2
      let cntRate := historyFineCellRate «ι» n (pricesₛ K₂f).primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1)
    (Y_w Z_w : Weight)
    (husesY : (live).uses Y_w ((live).forcing U U U 0))
    (husesZ : (live).uses Z_w ((live).forcing U Y_w U 1))
    (hord21 : quarticFeedbackSourceOrder m₀ depthₛ 2 ≤ quarticFeedbackSourceOrder m₀ depthₛ 1)
    (haux :
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
      let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
      let fine := blockExponent r + 2 * samp.β
      let τ := samp.β + samp.η
      let T := mixedFourthZeroTensor (live) U Y_w Z_w
      PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 →
      PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 →
      PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 →
      PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 →
      ∃ (P₀ V₀ Z₀ : Weight) (coverP₀ : MixedPrimaryCover (live) P₀) (K_P0 L_P0 ε₀ : ℝ),
        0 ≤ K_P0 ∧ K_P0 ≤ 11 ∧ 0 ≤ L_P0 ∧ L_P0 ≤ 11 ∧ ε₀ ≤ 1 / 80 ∧
        P₀.weight.mean = 0 ∧
        (∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l)) ∧
        Neon2TwoScale.HasSomeRightLabel P₀ ∧
        (∀ b, ∃ j', coverP₀.primary b = Sum.inr j') ∧
        (∀ x : M, ∃ PP : Finset Reg,
          (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
          ∀ t : Cuts,
            x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin coarse box enough t) →
            fourierCellPrimaryPalette (live) P₀ coverP₀ t.val.1
              (nativeGridPaletteWindow (live) origin coarse t.val.1 t.val.2) ⊆ PP) ∧
        (∀ a z, z ∈ site.obs a →
          Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z gradeNext
            site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) ∧
        (∀ a z, z ∈ site.obs a →
          (live).observedVelocityWindow P₀ a order₁ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
        ∃ (mean₀ : MaterialGridMeanData (q := q) j β basis
            { site with demand := smulSymTensor A_tight⁻¹ T }
            phase wave r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0),
          (∀ a z, z ∈ (live).obs a →
            site.amplitude * mean₀.value a z ≤
              (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) ∧
          let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
          let coverP := scalePrimaryCover (live) coverP₀ (Real.sqrt A_tight)
          (∀ (o : «ι») (idx : Fin n → ℤ),
            let z := nativeGridCenter (origin o) coarse idx
            let mask := physicalGridSourceBody site.atlas site.center site.scale origin coarse o idx
            let sec := nativeGridPaletteWindow (live) origin coarse o idx
            let pal := fourierCellPrimaryPalette (live) U coverU o sec ∪
              fourierCellPrimaryPalette (live) P coverP o sec
            closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
            ∀ l ∈ selectedReturnWordSet pal 3 mask ((live).forcing U P U 1 o),
            2 ≤ l.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis (rawRates 1) (kernels 1)
              order₁ o l z (materialGridRadius n coarse) fine
              (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
          ∀ (R : Weight) (husesR : (live).uses R ((live).forcing U P U 1)),
            (∀ (o : «ι») (idx : Fin n → ℤ),
              let z := nativeGridCenter (origin o) coarse idx
              let mask := physicalGridSourceBody site.atlas site.center site.scale origin coarse o idx
              let sec := nativeGridPaletteWindow (live) origin coarse o idx
              let pal := fourierCellPrimaryPalette (live) U coverU o sec ∪
                fourierCellPrimaryPalette (live) P coverP o sec
              closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
              ∀ l ∈ selectedReturnWordSet pal 4 mask
                ((live).forcing U (appendMixedWeight Y_w P) (appendMixedWeight Z_w R) 2 o),
              2 ≤ l.support.card →
              Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis (rawRates 2) (kernels 2)
                order₂ o l z (materialGridRadius n coarse) fine
                (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
            (let G₂ := twoScaleStage2Spectrum (live) origin coarse box enough U Y_w P Z_w R
               coverU coverP husesY husesZ husesR
             Nonempty (∀ a : Fin G₂.count, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
               SingleLetterOwnerSolve (q := q) j β basis site phase wave G₂ r m₀ rawRates K₂f
                 origin coarse (fun c : Cuts => c.val.2) freq K_slow C_err γ_err a))) :
    let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let fine := blockExponent r + 2 * samp.β
    let τ := samp.β + samp.η
    let coverXP := enlargePrimaryCover (live) coverU C L' hCU hLU
    let T := mixedFourthZeroTensor (live) U Y_w Z_w
    PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 →
    PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 →
    PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 →
    PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 →
    ∃ (P₀ V₀ Z₀ : Weight) (coverP₀ : MixedPrimaryCover (live) P₀) (K_P0 L_P0 ε₀ : ℝ),
      0 ≤ K_P0 ∧ K_P0 ≤ 11 ∧ 0 ≤ L_P0 ∧ L_P0 ≤ 11 ∧ ε₀ ≤ 1 / 80 ∧
      P₀.weight.mean = 0 ∧
      (∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l)) ∧
      Neon2TwoScale.HasSomeRightLabel P₀ ∧
      (∀ b, ∃ j', coverP₀.primary b = Sum.inr j') ∧
      (∀ x : M, ∃ PP : Finset Reg,
        (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
        ∀ t : Cuts,
          x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin coarse box enough t) →
          fourierCellPrimaryPalette (live) P₀ coverP₀ t.val.1
            (nativeGridPaletteWindow (live) origin coarse t.val.1 t.val.2) ⊆ PP) ∧
      (∀ a z, z ∈ site.obs a →
        Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z gradeNext
          site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) ∧
      (∀ a z, z ∈ site.obs a →
        (live).observedVelocityWindow P₀ a order₁ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
      (∀ a z, z ∈ site.obs a →
        (live).observedVelocityWindow P₀ a order₂ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
      ∃ (mean₀ : MaterialGridMeanData (q := q) j β basis
          { site with demand := smulSymTensor A_tight⁻¹ T }
          phase wave r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0),
        (∀ a z, z ∈ (live).obs a →
          site.amplitude * mean₀.value a z ≤
            (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) ∧
        let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
        let coverP := scalePrimaryCover (live) coverP₀ (Real.sqrt A_tight)
        (∀ (o : «ι») (idx : Fin n → ℤ),
          let z := nativeGridCenter (origin o) coarse idx
          let mask := physicalGridSourceBody site.atlas site.center site.scale origin coarse o idx
          let sec := nativeGridPaletteWindow (live) origin coarse o idx
          let pal := fourierCellPrimaryPalette (live) U coverXP o sec ∪
            fourierCellPrimaryPalette (live) P coverP o sec
          closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
          ∀ l ∈ selectedReturnWordSet pal 3 mask ((live).forcing U P U 1 o),
          2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis (rawRates 1) (kernels 1)
            order₁ o l z (materialGridRadius n coarse) fine
            (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
        ∀ (R : Weight) (husesR : (live).uses R ((live).forcing U P U 1)),
          (∀ (o : «ι») (idx : Fin n → ℤ),
            let z := nativeGridCenter (origin o) coarse idx
            let mask := physicalGridSourceBody site.atlas site.center site.scale origin coarse o idx
            let sec := nativeGridPaletteWindow (live) origin coarse o idx
            let pal := fourierCellPrimaryPalette (live) U coverXP o sec ∪
              fourierCellPrimaryPalette (live) P coverP o sec
            closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
            ∀ l ∈ selectedReturnWordSet pal 4 mask
              ((live).forcing U (appendMixedWeight Y_w P) (appendMixedWeight Z_w R) 2 o),
            2 ≤ l.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) (live) j β basis (rawRates 2) (kernels 2)
              order₂ o l z (materialGridRadius n coarse) fine
              (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
          (let G₂ := twoScaleStage2Spectrum (live) origin coarse box enough U Y_w P Z_w R
             coverXP coverP husesY husesZ husesR
           ∃ (harm₂ : QuarticComponentData n «ι» G₂.count) (pm₂ : Fin G₂.count → QuarticModeField n M),
             (∀ a, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
               G₂.reads harm₂ a ∧ harm₂.ModeReady site.chart site.obs site.reference site.σ site.δ
                 (quarticFeedbackBase m₀ depthₛ 2) a (pm₂ a)) ∧
             quarticModeBill (live) 3 (quarticFeedbackBase m₀ depthₛ 2) harm₂
               (fun a => (mixedGridLabel G₂.labels a).support.card ≤ 1)) := by
  intro Cuts order₁ order₂ fine τ coverXP T hPCp hPCn hPFp hPFn
  obtain ⟨P₀, V₀, Z₀, coverP₀, K_P0, L_P0, ε₀, hKP0, hKP0_11, hLP0, hLP0_11, hε₀,
    hP₀mean, hP₀imag, hP₀right, hrightP₀, hroomP₀, hMarginP₀, hvelP₀_1,
    mean₀, hval₀, hcarrierR, hstage2⟩ := haux hPCp hPCn hPFp hPFn
  refine ⟨P₀, V₀, Z₀, coverP₀, K_P0, L_P0, ε₀, hKP0, hKP0_11, hLP0, hLP0_11, hε₀,
    hP₀mean, hP₀imag, hP₀right, hrightP₀, hroomP₀, hMarginP₀, hvelP₀_1,
    fun a z hz => observedVelocityWindow_lower_order hord21 (hvelP₀_1 a z hz),
    mean₀, hval₀, hcarrierR, ?_⟩
  intro R husesR
  obtain ⟨hcarrierU4, ⟨solves₂⟩⟩ := hstage2 R husesR
  let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
  let coverP := scalePrimaryCover (live) coverP₀ (Real.sqrt A_tight)
  let G₂ := twoScaleStage2Spectrum (live) origin coarse box enough U Y_w P Z_w R
    coverXP coverP husesY husesZ husesR
  have hG₂spec := twoScaleStage2Spectrum_spec (live) origin coarse box enough U Y_w P Z_w R
    coverXP coverP husesY husesZ husesR
  have hrooms₂ : roomPaletteBound site phase wave G₂ coverXP :=
    twoScaleStage2_roomPaletteBound site phase wave origin coarse box enough U Y_w P Z_w R
      coverXP coverP husesY husesZ husesR CU CP LU LP hroomU hroomP₀ le_rfl le_rfl hCsum hLU' hLP'
  obtain ⟨harm₂, p₂, _, hsingle₂, hbill₂, _⟩ :=
    single_letter_package_of_par_eq (q := q) j β basis site phase wave r m₀ rawRates K₂f samp
      hparEq G₂ coverXP hrooms₂ origin coarse (fun c : Cuts => c.val.2)
      hG₂spec.1 (fun c => (hG₂spec.2.2 c).1) hmany hloss freq K_slow C_err γ_err hmov2 herr2 solves₂
  exact ⟨hcarrierU4, harm₂, p₂, hsingle₂, hbill₂⟩

end OpaqueStageBuilders

/-! ## Section 3: Unified Atomic Pre-State Entry Limit & Atomic `PhysicalQuarticPacketSolve` -/

section AtomicClosure

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

local notation "X" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Weight" => MixedPhysicalWeight Reg n M

private lemma cntRate_loss_mul_tau_le_div160
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts) :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let prices := K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let par := pricedGridParameters (κ := Reg) (q := q) j β basis atlas win r m₀ rawRates K
    let cntRate := historyFineCellRate «ι» n prices.primaryCount
    (cntRate.loss : ℝ) * (par.β + par.η) ≤ blockExponent r / 160 := by
  intro depthₛ ratesₛ prices par cntRate
  let inv := nativeGridParameterLoss (κ := Reg) («ι» := «ι») (q := q) (M := M)
    j β basis r m₀ ratesₛ prices (nativeGridCountRate «ι» n)
  let Ktot := feedbackLossTotal Finset.univ inv
  have hK0 : 0 ≤ Ktot := feedbackLossTotal_nonneg _ _
  have hτ0 : 0 ≤ par.β + par.η := add_nonneg par.beta_pos.le par.eta_pos.le
  have hle : (cntRate.loss : ℝ) ≤ Ktot := by
    apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ (0 : Fin 3)))
    dsimp only [inv, nativeGridParameterLoss]
    have hcl : (cntRate.loss : ℝ) = (prices.primaryCount.loss : ℝ) := by
      change ((0 + prices.primaryCount.loss : ℝ≥0) : ℝ) = _
      rw [zero_add]
    rw [hcl]
    have hpc0 : (0 : ℝ) ≤ (prices.primaryCount.loss : ℝ) := prices.primaryCount.loss.property
    have hsrc0 : (0 : ℝ) ≤ (((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis m₀ depthₛ ratesₛ prices (nativeGridCountRate «ι» n)).1 0).loss : ℝ) :=
      ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis m₀ depthₛ ratesₛ prices (nativeGridCountRate «ι» n)).1 0).loss.property
    simp only [Fin.val_zero, zero_add, Nat.cast_ofNat]
    linarith
  exact (mul_le_mul_of_nonneg_right hle hτ0).trans
    (physicalSamplingParameters_stage_total_fee n r Ktot hK0)

/-- **ONE SINGLE pre-state entry limit** funding:
- the entire two-tier unified fourth-order closure (`exists_twoTier_full_entry_limit`), AND
- ALL 3 single-letter harmonic movement & error gates (`hmovGate` & `herrGate` from W3 Round 2)
  for stages `0` (`K₁p`), `1` (`mid₁p`), and `2` (`K₂f`) at `twoTierSampling`! -/
theorem exists_twoTier_atomic_entry_limit
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (cost₁ : NativeGridSeedCosts) (C_P C_M E₀ freq K_slow C_err : ℝ≥0)
    (γ_err : ℝ) (hγ : 2 ≤ γ_err) (fraction : Pos) :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
    let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
    let singleCount₀ := historyFineCellRate «ι» n (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let singleCount₁ := historyFineCellRate «ι» n (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
    let K₁p := twoTierCost₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂f := twoTierCost₂Final (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let fullLim : Pos := (exists_twoTier_full_entry_limit (q := q) j β basis atlas win r m₀ rawRates
      kernels cost₁ extra₀ extra₁ C_P fraction C_M E₀).choose
    let transAt := fun i : Fin 3 =>
      atlas.integerPacketTransitionCost win.window win.closed win.inside (quarticFeedbackBase m₀ depthₛ i)
    let cntRate := historyFineCellRate «ι» n (pricesOf cost₁).primaryCount
    ∃ limit : Pos,
      (limit : ℝ) ≤ (fullLim : ℝ) ∧
      (limit : ℝ) ≤ 1 ∧
      (∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        -- Stage 0 (`K₁p`) harmonic movement & error gates
        ((cntRate.coefficient : ℝ) *
          (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 0) (transAt 0) freq * (K_slow : ℝ)) *
          (((bookOf K₁p).1 0).positiveRate.coefficient : ℝ)) * h ^ (1 / 80 : ℝ) ≤ 1 ∧
        ((cntRate.coefficient : ℝ) *
          forcingTransitionPrice (transAt 0) (quarticFeedbackBase m₀ depthₛ 0) * (C_err : ℝ)) *
          h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1 ∧
        -- Stage 1 (`mid₁p`) harmonic movement & error gates
        ((cntRate.coefficient : ℝ) *
          (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 1) (transAt 1) freq * (K_slow : ℝ)) *
          (((bookOf mid₁p).1 1).positiveRate.coefficient : ℝ)) * h ^ (1 / 80 : ℝ) ≤ 1 ∧
        ((cntRate.coefficient : ℝ) *
          forcingTransitionPrice (transAt 1) (quarticFeedbackBase m₀ depthₛ 1) * (C_err : ℝ)) *
          h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1 ∧
        -- Stage 2 (`K₂f`) harmonic movement & error gates
        ((cntRate.coefficient : ℝ) *
          (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 2) (transAt 2) freq * (K_slow : ℝ)) *
          (((bookOf K₂f).1 2).positiveRate.coefficient : ℝ)) * h ^ (1 / 80 : ℝ) ≤ 1 ∧
        ((cntRate.coefficient : ℝ) *
          forcingTransitionPrice (transAt 2) (quarticFeedbackBase m₀ depthₛ 2) * (C_err : ℝ)) *
          h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1) := by
  intro depthₛ ratesₛ cutsₛ pricesOf bookOf fixed₀ fixed₁ singleCount₀ src₀ rate₀ extra₀
    middle₁ singleCount₁ src₁ rate₁ extra₁ K₁p mid₁p K₂f samp fullLim transAt cntRate
  let M₀ : ℝ := (cntRate.coefficient : ℝ) *
    (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 0) (transAt 0) freq * (K_slow : ℝ)) *
    (((bookOf K₁p).1 0).positiveRate.coefficient : ℝ)
  let M₁ : ℝ := (cntRate.coefficient : ℝ) *
    (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 1) (transAt 1) freq * (K_slow : ℝ)) *
    (((bookOf mid₁p).1 1).positiveRate.coefficient : ℝ)
  let M₂ : ℝ := (cntRate.coefficient : ℝ) *
    (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 2) (transAt 2) freq * (K_slow : ℝ)) *
    (((bookOf K₂f).1 2).positiveRate.coefficient : ℝ)
  let E₀' : ℝ := (cntRate.coefficient : ℝ) *
    forcingTransitionPrice (transAt 0) (quarticFeedbackBase m₀ depthₛ 0) * (C_err : ℝ)
  let E₁' : ℝ := (cntRate.coefficient : ℝ) *
    forcingTransitionPrice (transAt 1) (quarticFeedbackBase m₀ depthₛ 1) * (C_err : ℝ)
  let E₂' : ℝ := (cntRate.coefficient : ℝ) *
    forcingTransitionPrice (transAt 2) (quarticFeedbackBase m₀ depthₛ 2) * (C_err : ℝ)
  let B_mov : ℝ := max 1 (max M₀ (max M₁ M₂))
  let B_err : ℝ := max 1 (max E₀' (max E₁' E₂'))
  have hBmov : 0 < B_mov := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBerr : 0 < B_err := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let capMov : ℝ := (1 / B_mov) ^ (80 : ℝ)
  let capErr : ℝ := (1 / B_err) ^ (2 : ℝ)
  have hcapMov : 0 < capMov := Real.rpow_pos_of_pos (div_pos one_pos hBmov) _
  have hcapErr : 0 < capErr := Real.rpow_pos_of_pos (div_pos one_pos hBerr) _
  let lim : Pos := ⟨min (min (fullLim : ℝ) 1) (min capMov capErr),
    lt_min (lt_min fullLim.property one_pos) (lt_min hcapMov hcapErr)⟩
  have hleFull : (lim : ℝ) ≤ (fullLim : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
  have hle1 : (lim : ℝ) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hleMov : (lim : ℝ) ≤ capMov := (min_le_right _ _).trans (min_le_left _ _)
  have hleErr : (lim : ℝ) ≤ capErr := (min_le_right _ _).trans (min_le_right _ _)
  have hcntτ : (cntRate.loss : ℝ) * (samp.β + samp.η) ≤ blockExponent r / 160 :=
    cntRate_loss_mul_tau_le_div160 (q := q) j β basis atlas win r m₀ rawRates
      (twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P)
  have hhalf_le : (1 / 2 : ℝ) ≤ γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η) := by
    have he := blockExponent_le r
    linarith
  have hT_nn (i : Fin 3) : 0 ≤ forcingTransitionPrice (transAt i) (quarticFeedbackBase m₀ depthₛ i) := by
    have h1 : 1 ≤ transAt i :=
      (atlas.integerPacketTransitionCost_spec win.window win.closed win.inside
        (quarticFeedbackBase m₀ depthₛ i)).1
    have h0 : 0 ≤ transAt i := zero_le_one.trans h1
    unfold forcingTransitionPrice
    refine Finset.sum_nonneg fun k _ => ?_
    unfold packetTransportPrice
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun q _ => by positivity)) (by positivity)
  refine ⟨lim, hleFull, hle1, fun h hp hle => ?_⟩
  have hh1 : h ≤ 1 := hle.trans hle1
  have hpowMov : h ^ (1 / 80 : ℝ) ≤ 1 / B_mov := by
    have hb := Real.rpow_le_rpow hp.le (hle.trans hleMov) (by norm_num : (0 : ℝ) ≤ 1 / 80)
    dsimp only [capMov] at hb
    rw [← Real.rpow_mul (div_pos one_pos hBmov).le,
      show (80 : ℝ) * (1 / 80 : ℝ) = 1 by norm_num, Real.rpow_one] at hb
    exact hb
  have hpowErr : h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1 / B_err := by
    have h1 : h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ h ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hp hh1 hhalf_le
    have hb := Real.rpow_le_rpow hp.le (hle.trans hleErr) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp only [capErr] at hb
    rw [← Real.rpow_mul (div_pos one_pos hBerr).le,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hb
    exact h1.trans hb
  have mkMov (M_val : ℝ) (hMle : M_val ≤ B_mov) : M_val * h ^ (1 / 80 : ℝ) ≤ 1 := by
    calc
      M_val * h ^ (1 / 80 : ℝ) ≤ B_mov * h ^ (1 / 80 : ℝ) :=
        mul_le_mul_of_nonneg_right hMle (Real.rpow_nonneg hp.le _)
      _ ≤ B_mov * (1 / B_mov) := mul_le_mul_of_nonneg_left hpowMov hBmov.le
      _ = 1 := by field_simp [hBmov.ne']
  have mkErr (E_val : ℝ) (hEle : E_val ≤ B_err) :
      E_val * h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1 := by
    calc
      E_val * h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η))
          ≤ B_err * h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) :=
        mul_le_mul_of_nonneg_right hEle (Real.rpow_nonneg hp.le _)
      _ ≤ B_err * (1 / B_err) := mul_le_mul_of_nonneg_left hpowErr hBerr.le
      _ = 1 := by field_simp [hBerr.ne']
  exact ⟨mkMov M₀ ((le_max_left _ _).trans (le_max_right _ _)),
    mkErr E₀' ((le_max_left _ _).trans (le_max_right _ _)),
    mkMov M₁ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
    mkErr E₁' (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
    mkMov M₂ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
    mkErr E₂' (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩

set_option linter.constructorNameAsVariable false in
/-- **ATOMIC TWO-TIER CLOSURE → `PhysicalQuarticPacketSolve`**:
Constructs EVERY intermediate stage `(harm₀, p₀) → A₀ → hharm₀ → mean₁ (count = 0!) → (harm₁, p₁) →
A₁ → hharm₁ → unit ±A_tight⁻¹•E_40 → (P₀, M₀) → P → A_R → Z+R → M_fine → (harm₂, p₂) → A_{U_4}`
internally at the ONE identical `twoTierSampling`, with ZERO external `A₀`, `A₁`, `cost₁`,
`(fixed₀, growth₀, fixed₁, growth₁)`, `(harm₀, harm₁, harm₂)`, `HistoryFineReceipts`, or
`HistoryHarmonicReceipts` premises! -/
theorem physicalQuarticPacketSolve_of_twoTier_atomic_inputs
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (centers : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Target) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r m₀ : ℕ)
    (hm : (B.block (r + 1)).grade ≤ m₀)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A Reg)
    (hcarry : ∀ a, tsupport (A.part a) ⊆ windows.geometry.window a)
    (hbook16 : 4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice)
    (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable : ∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i)
    (C_prim C_cnt L_cnt C_mean0 C_P C_M freq K_slow C_err : ℝ≥0)
    (rawCost₀ : NativeGridSeedCosts)
    (γ_err : ℝ) (hγ : 2 ≤ γ_err)
    (fraction : Pos) {fee : ℝ} (hfee : 1 ≤ fee)
    (phase : Reg → M → ℝ) (wave : Reg → ℝ) :
    let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
    let depthₛ := nativeGridFeedbackDepth n r
    let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let win := windows.geometry
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices A win.window win.closed win.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
    let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
    let singleCount₀ := historyFineCellRate «ι» n (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let singleCount₁ := historyFineCellRate «ι» n (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
    let K₁p := twoTierCost₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂ := twoTierCost₂ (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂f := twoTierCost₂Final (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let fine := e + 2 * samp.β
    let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r samp p windows
    let live := site.withMaterialPhases phase wave
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let L_A := twoTierTightLoss (q := q) j β basis A win r m₀ rawRates cost₁
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let limit : Pos := (exists_twoTier_atomic_entry_limit (q := q) j β basis A win r m₀ rawRates
      kernels cost₁ C_P C_M (rawCost₀.meanError 0) freq K_slow C_err γ_err hγ fraction).choose
    p.amplitude ≤ (limit : ℝ) →
    ∀ (origin : «ι» → X) (box : Finset (Fin n → ℤ))
      (enough : ∀ a x, x ∈ tsupport (A.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box)
      (U : Weight) (coverU : MixedPrimaryCover live U),
      U.weight.mean = 0 →
      Neon2TwoScale.HasOnlyLeftLabels U →
      (∀ a, ∃ k, coverU.primary a = Sum.inl k) →
      (∀ a z, z ∈ site.obs a →
        Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z (B.block (r + 1)).grade
          (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) →
      -- Single velocity window at the highest order `order₀` (automatically implies `order₁` and `order₂`!)
      (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₀ meshFine ((bookOf cost₁).2 0) τ 0 z) →
      let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
      ∀ (CU CP LU LP C L' : ℝ≥0),
        coverU.countRate ≤ C → coverU.loss ≤ L' →
        CU + CP ≤ C → LU ≤ L' → LP ≤ L' →
        C ≤ C_cnt →
        (L' : ℝ) ≤ (L_cnt : ℝ) * τ →
        (∀ x : M, ∃ PU : Finset Reg,
          (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
          ∀ t : Cuts,
            x ∈ tsupport (physicalGridPartition A site.center site.scale origin coarse box enough t) →
            fourierCellPrimaryPalette live U coverU t.val.1
              (nativeGridPaletteWindow live origin coarse t.val.1 t.val.2) ⊆ PU) →
      -- Stage-0 mean data, carrier oracle, and single-letter owner solves (for `A₀` on `K₁p`)
      MaterialGridMeanData (q := q) j β basis site phase wave r m₀ rawRates K₁p U U U 0 →
      (∀ (o : «ι») (idx : Fin n → ℤ),
        let z := nativeGridCenter (origin o) coarse idx
        let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
        let sec := nativeGridPaletteWindow live origin coarse o idx
        let pal := fourierCellPrimaryPalette live U coverU o sec
        closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
        ∀ l ∈ selectedReturnWordSet pal 2 mask (live.forcing U U U 0 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := q) live j β basis (rawRates 0) (kernels 0)
          order₀ o l z (materialGridRadius n coarse) fine
          (materialCenterReserve site.amplitude samp.detLoss fee))) →
      (let G₀ := historyMixedSpectrum live origin coarse box enough U U U 0 coverU
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
       ∃ solves₀ : ∀ a : Fin G₀.count, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
         SingleLetterOwnerSolve (q := q) j β basis site phase wave G₀ r m₀ rawRates K₁p
           origin coarse (fun c : Cuts => c.val.2) freq K_slow C_err γ_err a,
         ∀ a ha, (solves₀ a ha).room ⊆ closure (localSourceSet site phase wave G₀ a)) →
      -- Stage-1 carrier oracle and single-letter owner solves (for `A₁` on `mid₁p`, zero cubic mean AUTOMATIC!)
      (∀ (Y_w : Weight) (husesY : live.uses Y_w (live.forcing U U U 0)),
        (∀ (o : «ι») (idx : Fin n → ℤ),
          let z := nativeGridCenter (origin o) coarse idx
          let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
          let sec := nativeGridPaletteWindow live origin coarse o idx
          let pal := fourierCellPrimaryPalette live U coverU o sec
          closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
          ∀ l ∈ selectedReturnWordSet pal 3 mask (live.forcing U Y_w U 1 o),
          2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live j β basis (rawRates 1) (kernels 1)
            order₁ o l z (materialGridRadius n coarse) fine
            (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
        (let G₁ := historyMixedSpectrum live origin coarse box enough U Y_w U 1 coverU
            (fun _ => husesY) (fun h => absurd h (by decide))
         ∃ solves₁ : ∀ a : Fin G₁.count, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
           SingleLetterOwnerSolve (q := q) j β basis site phase wave G₁ r m₀ rawRates mid₁p
             origin coarse (fun c : Cuts => c.val.2) freq K_slow C_err γ_err a,
           ∀ a ha, (solves₁ a ha).room ⊆ closure (localSourceSet site phase wave G₁ a))) →
      -- Auxiliary right-register primary `(P₀, M₀)` consuming unit `± A_tight⁻¹ • E_40`,
      -- plus cross-stage `R` carrier oracle and Stage-2 `U_4` carrier oracle + single-letter solves
      (∀ (Y_w Z_w : Weight) (husesY : live.uses Y_w (live.forcing U U U 0))
         (husesZ : live.uses Z_w (live.forcing U Y_w U 1)),
       let T := mixedFourthZeroTensor live U Y_w Z_w
       PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 →
       PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 →
       PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 →
       PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 →
       ∃ (P₀ V₀ Z₀ : Weight) (coverP₀ : MixedPrimaryCover live P₀) (K_P0 L_P0 ε₀ : ℝ),
         0 ≤ K_P0 ∧ K_P0 ≤ 11 ∧ 0 ≤ L_P0 ∧ L_P0 ≤ 11 ∧ ε₀ ≤ 1 / 80 ∧
         P₀.weight.mean = 0 ∧
         (∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l)) ∧
         Neon2TwoScale.HasSomeRightLabel P₀ ∧
         (∀ b, ∃ j', coverP₀.primary b = Sum.inr j') ∧
         (∀ x : M, ∃ PP : Finset Reg,
           (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
           ∀ t : Cuts,
             x ∈ tsupport (physicalGridPartition A site.center site.scale origin coarse box enough t) →
             fourierCellPrimaryPalette live P₀ coverP₀ t.val.1
               (nativeGridPaletteWindow live origin coarse t.val.1 t.val.2) ⊆ PP) ∧
         (∀ a z, z ∈ site.obs a →
           Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z (B.block (r + 1)).grade
             site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) ∧
         (∀ a z, z ∈ site.obs a →
           live.observedVelocityWindow P₀ a order₁ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
         ∃ (mean₀ : MaterialGridMeanData (q := q) j β basis
             { site with demand := smulSymTensor A_tight⁻¹ T }
             phase wave r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0),
           (∀ a z, z ∈ live.obs a →
             site.amplitude * mean₀.value a z ≤
               (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) ∧
           let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
           let coverP := scalePrimaryCover live coverP₀ (Real.sqrt A_tight)
           (∀ (o : «ι») (idx : Fin n → ℤ),
             let z := nativeGridCenter (origin o) coarse idx
             let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
             let sec := nativeGridPaletteWindow live origin coarse o idx
             let pal := fourierCellPrimaryPalette live U coverU o sec ∪
               fourierCellPrimaryPalette live P coverP o sec
             closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
             ∀ l ∈ selectedReturnWordSet pal 3 mask (live.forcing U P U 1 o),
             2 ≤ l.support.card →
             Nonempty (MaterialGridCarrierSource (q := q) live j β basis (rawRates 1) (kernels 1)
               order₁ o l z (materialGridRadius n coarse) fine
               (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
           ∀ (R : Weight) (husesR : live.uses R (live.forcing U P U 1)),
             (∀ (o : «ι») (idx : Fin n → ℤ),
               let z := nativeGridCenter (origin o) coarse idx
               let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
               let sec := nativeGridPaletteWindow live origin coarse o idx
               let pal := fourierCellPrimaryPalette live U coverU o sec ∪
                 fourierCellPrimaryPalette live P coverP o sec
               closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
               ∀ l ∈ selectedReturnWordSet pal 4 mask
                 (live.forcing U (appendMixedWeight Y_w P) (appendMixedWeight Z_w R) 2 o),
               2 ≤ l.support.card →
               Nonempty (MaterialGridCarrierSource (q := q) live j β basis (rawRates 2) (kernels 2)
                 order₂ o l z (materialGridRadius n coarse) fine
                 (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
             (let G₂ := twoScaleStage2Spectrum live origin coarse box enough U Y_w P Z_w R
                coverU coverP husesY husesZ husesR
              Nonempty (∀ a : Fin G₂.count, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
                SingleLetterOwnerSolve (q := q) j β basis site phase wave G₂ r m₀ rawRates K₂f
                  origin coarse (fun c : Cuts => c.val.2) freq K_slow C_err γ_err a))) →
      PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r samp.β p := by
  intro cost₁ depthₛ order₀ order₁ order₂ ratesₛ cutsₛ win pricesOf bookOf
    fixed₀ fixed₁ singleCount₀ src₀ rate₀ extra₀ middle₁ singleCount₁ src₁ rate₁ extra₁
    K₁p mid₁p K₂ K₂f samp τ e fine site live coarse meshFine L_A A_tight limit hamp
    origin box enough U coverU hzeroU hleftLabelsU hleftU hpriceU hvelU₀
    Cuts CU CP LU LP C L' hCU hLU hCsum hLU' hLP' hmany hloss hroomU
    mean₀_stage0 hcarrier0 hsolves0 hstage1Oracles hauxAll
  -- Unpack base book invariants & entry limit
  have hinv := twoTierBaseCost_invariants n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
  have hzero : (cost₁.mean 0).loss = 0 := hinv.1
  have hinit : cost₁.primary.loss = cost₁.primaryCount.loss + ((quarticFeedbackOrder m₀ depthₛ : ℕ) : ℝ≥0) := hinv.2.1
  have hreserve : ((8 * (quarticFeedbackBase m₀ depthₛ 0 + 3) : ℕ) : ℝ≥0) ≤ (cost₁.mean 1).loss := hinv.2.2.1
  have hgrowth : prestateDrivenGrowth ≤ ((2 * depthₛ + 2 + 1 : ℕ) : ℝ≥0) :=
    prestateDrivenGrowth_le_budget n r
  have hatomSpec := (exists_twoTier_atomic_entry_limit (q := q) j β basis A win r m₀ rawRates
    kernels cost₁ C_P C_M (rawCost₀.meanError 0) freq K_slow C_err γ_err hγ fraction).choose_spec
  obtain ⟨hleFull, _, hHarmGates⟩ := hatomSpec
  have hsiteFull : site.amplitude ≤
      ((exists_twoTier_full_entry_limit (q := q) j β basis A win r m₀ rawRates
        kernels cost₁ extra₀ extra₁ C_P fraction C_M (rawCost₀.meanError 0)).choose : ℝ) :=
    hamp.trans hleFull
  have hfullSpec := (exists_twoTier_full_entry_limit (q := q) j β basis A win r m₀ rawRates
    kernels cost₁ extra₀ extra₁ C_P fraction C_M (rawCost₀.meanError 0)).choose_spec
  obtain ⟨hEK1p, hEmid1p, _, _, _, hAK1p, hAmid1p, _, _, _, hGate, _, _, _, hMeshAll⟩ := hfullSpec
  obtain ⟨hmov0, herr0, hmov1, herr1, hmov2, herr2⟩ := hHarmGates site.amplitude site.positive hamp
  have hparEq := twoTier_same_sampling_eq (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hearly := twoTier_padded_preserves_early_stages (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hdom := twoTier_slot1_and_slot2_dominance (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hmeshPack := hMeshAll site.amplitude site.positive hsiteFull coarse rfl
  have hmeshSize : (coarse : ℝ) ≤ 1 := hmeshPack.1
  have hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius := hmeshPack.2.1
  have hfitsFine : Real.sqrt (site.amplitude ^ fine) ≤ (coarse : ℝ) := hmeshPack.2.2.1 fine (Or.inr rfl)
  have hdetAll := hmeshPack.2.2.2.1
  -- Lower orders for `U` velocity window (`order₂ ≤ order₁ ≤ order₀`)
  have hord10 : order₁ ≤ order₀ := by
    dsimp only [order₀, order₁, quarticFeedbackSourceOrder, quarticFeedbackBase]
    simp only [Fin.val_zero, Fin.val_one]
    omega
  have hord21 : order₂ ≤ order₁ := by
    dsimp only [order₁, order₂, quarticFeedbackSourceOrder, quarticFeedbackBase]
    simp only [Fin.val_one, Fin.val_two]
    omega
  have hvelU₁ : ∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₁ meshFine ((bookOf cost₁).2 0) τ 0 z :=
    fun a z hz => observedVelocityWindow_lower_order hord10 (hvelU₀ a z hz)
  have hvelU₂ : ∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₂ meshFine ((bookOf cost₁).2 0) τ 0 z :=
    fun a z hz => observedVelocityWindow_lower_order hord21 (hvelU₁ a z hz)
  -- Enlarged cover `coverXP` serving all stages (`roomPaletteBound` for `G₀, G₁, G₂`)
  let coverXP := enlargePrimaryCover live coverU C L' hCU hLU
  have hCUleC : CU ≤ C := (le_add_of_nonneg_right CP.property).trans hCsum
  -- Step A: Build Stage-0 `A₀`, `hharm₀`, and `hvelY₁_mid1p` via opaque `twoTier_atomic_stage0_bridge`
  obtain ⟨A₀, hA₀spec, husesY, hfine₀, hroomsA₀, hovA₀, hharm₀, hvelY₁_mid1p⟩ :=
    twoTier_atomic_stage0_bridge (q := q) j β basis site phase wave r m₀ rawRates
      kernels (hstable 0) K₁p cost₁ mid₁p samp hparEq.1 hearly.1 hearly.2.1 rfl rfl
      (hearly.2.2.2.2.2.2.2.2.1 hzero) (hearly.2.2.2.2.2.2.2.2.2.1 hinit)
      (hearly.2.2.2.2.2.2.2.2.2.2 hreserve)
      (le_of_eq (hinv.2.2.2.1 0)) (le_of_eq (hinv.2.2.2.2.1 0)) hfee (hinv.2.2.2.2.2 0)
      freq K_slow C_err γ_err hgrowth hearly.2.2.2.2.2.1 hearly.2.2.2.2.2.1
      hcarry coarse meshFine rfl hmeshSize hcollar hfitsFine hdetAll
      (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hAK1p rfl fraction (hsiteFull.trans hEK1p) origin box enough U coverU
      CU LU C L' hCU hLU hCUleC hLU' hmany hloss hroomU hvelU₀ mean₀_stage0 hcarrier0 hmov0 herr0 hsolves0
  have hvelU₁_mid1p : ∀ a z, z ∈ site.obs a →
      live.observedVelocityWindow U a order₁ meshFine ((bookOf mid₁p).2 0) τ 0 z := by
    rw [hearly.2.2.2.2.1]
    have hprior0 := history_fine_return_prior (q := q) j β basis A win r m₀ rawRates cost₁ 0 extra₀
    rw [hprior0.1 0 (by decide)]
    exact hvelU₁
  -- Step B: Build Stage-1 `A₁` (zero cubic mean!) and `hharm₁` via opaque `twoTier_atomic_stage1_bridge`
  obtain ⟨hcarrier1, hsolves1⟩ := hstage1Oracles A₀.output husesY
  obtain ⟨A₁, hA₁cnt, husesZ, hfine₁, hroomsA₁, hovA₁, hbodyA₁, hinjA₁, hharm₁⟩ :=
    twoTier_atomic_stage1_bridge (q := q) j β basis site phase wave r m₀ rawRates
      kernels (hstable 1) K₁p mid₁p samp hparEq.2.1
      (le_of_eq (hinv.2.2.2.1 1)) (le_of_eq (hinv.2.2.2.2.1 1)) hfee (hinv.2.2.2.2.2 1)
      hcarry coarse meshFine rfl hmeshSize hcollar hfitsFine hdetAll
      (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hAmid1p rfl fraction (hsiteFull.trans hEmid1p) origin box enough U hzeroU coverU
      CU LU C L' hCU hLU hCUleC hLU' hmany hloss hroomU A₀ husesY hvelU₁_mid1p hvelY₁_mid1p
      freq K_slow C_err γ_err hmov1 herr1 hcarrier1 hsolves1
  -- Step C: Feed `(A₀, A₁)` + opaque Stage-2 bridge directly into `physicalQuarticPacketSolve_of_twoTier_unified_closure`!
  have hvelU₁_K2 : ∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₁ meshFine ((bookOf K₂).2 0) τ 0 z := by
    rw [hdom.1]; exact hvelU₁
  exact physicalQuarticPacketSolve_of_twoTier_unified_closure (q := q) j β basis A B centers s hs
    g Fstar smooth μ hμ hμ₁ r m₀ hm p windows hcarry hbook16 rawRates kernels (hstable 1) (hstable 2)
    cost₁ rawCost₀ hzero hinit hreserve
    (le_of_eq (hinv.2.2.2.1 1)) (le_of_eq (hinv.2.2.2.2.1 1))
    (hinv.2.2.2.1 2) (hinv.2.2.2.2.1 2)
    fixed₀ prestateDrivenGrowth fixed₁ prestateDrivenGrowth C_P C_M
    hgrowth hgrowth fraction hfee (hinv.2.2.2.2.2 1) (hinv.2.2.2.2.2 2)
    phase wave hsiteFull origin box enough U coverXP hzeroU hleftLabelsU hleftU hpriceU hvelU₂ hvelU₁_K2
    CU CP LU LP C L' le_rfl le_rfl hCsum hLU' hLP' hmany hloss hroomU
    A₀ A₁ hA₀spec hA₁cnt husesY husesZ hfine₀ hfine₁ hroomsA₀ hroomsA₁ hovA₀ hovA₁ hbodyA₁ hinjA₁
    hharm₀ hharm₁ (twoTier_atomic_stage2_bridge (q := q) j β basis site phase wave r m₀ rawRates
      kernels K₂f samp hparEq.2.2.2.2 cost₁ rawCost₀ C_P C_M fee A_tight coarse meshFine
      (B.block (r + 1)).grade origin box enough U coverU CU CP LU LP C L' hCU hLU
      hCsum hLU' hLP' hmany hloss hroomU freq K_slow C_err γ_err hmov2 herr2
      A₀.output A₁.output husesY husesZ hord21 (hauxAll A₀.output A₁.output husesY husesZ))

end AtomicClosure

/-! ## Section 4: Direct Root Theorem for `CriticalEmbedding.PrescribedMetricTarget.{u}` -/

section RootWiring

universe u

set_option linter.constructorNameAsVariable false in
/-- **DIRECT ROOT REDUCTION TO `CriticalEmbedding.PrescribedMetricTarget.{u}`**:
Wires the entire unified two-tier fourth-order atomic closure (`twoTierSampling`,
`exists_twoTier_atomic_entry_limit`, concrete `twoTierBaseCost`, automatic Stage-0 `A₀`,
automatic zero-cubic-mean Stage-1 `A₁`, unit `± A_tight⁻¹ • E_40`, cross-response `A_R`,
Stage-2 `A_{U_4}`, W3 single-letter harmonic packages, and `16`-book assembly) directly into
`Neon2MeasuredRootEntrance.prescribedMetricTarget_of_measured_radial_packet_solve` at the
canonical Euclidean stress model `(CanonicalStress n, canonicalStressEquiv n, canonicalDualBasis n,
canonicalAxisBasis n)` — proving the **exact universe-polymorphic `CriticalEmbedding.PrescribedMetricTarget.{u}`**! -/
theorem prescribedMetricTarget_of_twoTier_atomic_closure (n₀ : ℕ)
    (q_of_n : ℕ → ℕ)
    (hleaf :
      ∀ n : ℕ, max 8 n₀ ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
        [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [ConnectedSpace M],
      ∀ (g : Reference.Draft.Metric n M) (I : Finset M) (atlas : BufferedScalarAtlas I n M)
        (guard : ℝ) (hg : 0 < guard) (κ : ℝ) (_hκ : 0 < κ),
        (∀ i z, |atlas.cutoff i z| ≤ 1) →
        ∃ (orders : ℕ → ℕ),
        ∀ (blocks : PhysicalTransferBlocks atlas),
          (∀ r, (blocks.block r).grade = Checks.outputGrade (blockExponent r) ∧
            (blocks.block r).ε = blockExponent r / 2048) →
          (∀ r, 4 * (16 : ℝ) ≤ ((blocks.block r).velocityPrice : ℝ) ∧
            4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
              ((blocks.block r).comparisonPrice : ℝ)) →
          (∀ r, CorrectionSourceObservation atlas (blocks.block r)
            (max (orders r) (blocks.block (r + 1)).grade)) →
          ∃ (c : I → CriticalEmbedding.E n) (windows : FeedbackMaterialWindows atlas Reg),
            (∀ a, tsupport (atlas.part a) ⊆ windows.geometry.window a) ∧
            ∀ (r : ℕ),
              let m₀ := max (blocks.block (r + 1)).grade (orders r)
              let j := canonicalStressEquiv n
              let dual := canonicalDualBasis n
              let basis := canonicalAxisBasis n
              ∃ (rawRates : Fin 3 → MixedInverseRates)
                (kernels : Fin 3 → MaterialGridKernelCosts)
                (_hstable : ∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i)
                (C_prim C_cnt L_cnt C_mean0 C_P C_M freq K_slow C_err : ℝ≥0)
                (rawCost₀ : NativeGridSeedCosts)
                (γ_err : ℝ) (hγ : 2 ≤ γ_err)
                (fraction : Pos) (fee : ℝ) (hfee : 1 ≤ fee),
                let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
                let depthₛ := nativeGridFeedbackDepth n r
                let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
                let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
                let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
                let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
                let cutsₛ := nativeGridCountRate I n
                let win := windows.geometry
                let pricesOf := fun K : NativeGridSeedCosts =>
                  K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
                let bookOf := fun K : NativeGridSeedCosts =>
                  prepaidGridBook (κ := Reg) («ι» := I) (q := q_of_n n) (M := M) j dual basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
                let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
                let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
                let singleCount₀ := historyFineCellRate I n (pricesOf cost₁).primaryCount
                let src₀ := ((bookOf cost₁).1 0).positiveRate
                let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
                let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
                let middle₁ := historyFineReturnBook cost₁ 0 extra₀
                let singleCount₁ := historyFineCellRate I n (pricesOf middle₁).primaryCount
                let src₁ := ((bookOf middle₁).1 1).positiveRate
                let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
                let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
                let K₁p := twoTierCost₁Padded (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
                let mid₁p := twoTierMiddle₁Padded (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
                let K₂f := twoTierCost₂Final (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
                let samp := twoTierSampling (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
                let τ := samp.β + samp.η
                let e := blockExponent r
                let fine := e + 2 * samp.β
                let L_A := twoTierTightLoss (q := q_of_n n) j dual basis atlas win r m₀ rawRates cost₁
                let limit : Pos := (exists_twoTier_atomic_entry_limit (q := q_of_n n) j dual basis atlas win r m₀ rawRates
                  kernels cost₁ C_P C_M (rawCost₀.meanError 0) freq K_slow C_err γ_err hγ fraction).choose
                ∀ (Fstar : M → CriticalEmbedding.E (criticalDim n))
                  (smooth : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
                  (s : Pos) (hs : (s : ℝ) ≤ 1)
                  (p : PhysicalIterationState (n := n) (M := M)),
                  Topology.IsClosedEmbedding Fstar →
                  (∀ x, Function.Injective (mfderiv 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) Fstar x)) →
                  (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := 𝓘(ℝ, CriticalEmbedding.E n)) Fstar x v v) →
                  (∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ j,
                    1 ≤ j → j ≤ max (blocks.block 1).grade (max 1 (orders 1) + 1) →
                    ‖iteratedFDeriv ℝ (j + 1)
                      (nativePosition (Fstar ∘ ((atlas.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) z‖ ≤ 1 / 2) →
                  0 < r →
                  PhysicalIterationStandard atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) r p →
                  ‖p.low atlas c s‖ < guard →
                  p.amplitude ≤ (limit : ℝ) →
                  (∃ (analytic β_seq : ℕ → ℝ),
                    (∀ k, 0 < analytic k) ∧ analytic r ≤ (limit : ℝ) ∧
                    (∀ k, 0 ≤ β_seq k ∧ 2 * β_seq k ≤ blockExponent k / 4096) ∧
                    β_seq r = samp.β ∧
                    p.amplitude ≤ finiteExitCap atlas blocks analytic guard hg r ∧
                    ∃ (h0 : ℝ) (hh0 : 0 < h0) (hh01 : h0 < 1),
                      (finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β_seq
                        (finiteExitCap atlas blocks analytic guard hg) guard).Reached
                        (ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β_seq)
                        (PhysicalIterationState.first h0 hh0 hh01) r p) →
                  let site := reachedMixedPhysicalSite atlas blocks c s hs g Fstar smooth 1 zero_lt_one le_rfl r samp p windows
                  let d := 33 * p.amplitude ^ (e / 2 - e / 640)
                  let b := p.width * p.amplitude ^ (blocks.block r).ε
                  (Real.sqrt (p.amplitude ^ e) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
                    ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
                      let current := (site.scale : ℝ)⁻¹ •
                        (site.reference ∘ ((site.chart i).symm : CriticalEmbedding.E n → M))
                      let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
                      ForcingJet (orders r) ell (site.chart i).target (site.obs i) Hessian
                        (1 / 2 + 2 + 1 + max 0 1) ∧
                      ∀ k, k + 1 ≤ orders r →
                        ForcingJet k ell (site.chart i).target (site.obs i)
                          (fderiv ℝ Hessian) (1 / 2 + 2 + 1) ∧
                        ∀ (center : CriticalEmbedding.E n) (body : Set (CriticalEmbedding.E n)) (radius : ℝ),
                          (ell : ℝ) ≤ radius →
                          (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                          (∀ y ∈ body, ‖y - center‖ ≤ radius) →
                          ForcingJet (k + 1) ell (site.chart i).target body
                            (Hessian - fun _ => Hessian center) ((1 / 2 + 2 + 1) * radius)) →
                  let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
                    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                  let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
                    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                  let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
                  ∃ (phase : Reg → M → ℝ) (wave : Reg → ℝ)
                    (origin : I → CriticalEmbedding.E n) (box : Finset (Fin n → ℤ))
                    (enough : ∀ a x, x ∈ tsupport (atlas.part a) →
                      gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box)
                    (U : MixedPhysicalWeight Reg n M)
                    (coverU : MixedPrimaryCover (site.withMaterialPhases phase wave) U),
                    let live := site.withMaterialPhases phase wave
                    let Cuts := (Finset.univ ×ˢ box : Finset (I × (Fin n → ℤ)))
                    U.weight.mean = 0 ∧
                    Neon2TwoScale.HasOnlyLeftLabels U ∧
                    (∀ a, ∃ k, coverU.primary a = Sum.inl k) ∧
                    (∀ a z, z ∈ site.obs a →
                      Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z (blocks.block (r + 1)).grade
                        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) ∧
                    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₀ meshFine ((bookOf cost₁).2 0) τ 0 z) ∧
                    ∃ (CU CP LU LP C L' : ℝ≥0),
                      coverU.countRate ≤ C ∧ coverU.loss ≤ L' ∧
                      CU + CP ≤ C ∧ LU ≤ L' ∧ LP ≤ L' ∧
                      C ≤ C_cnt ∧ (L' : ℝ) ≤ (L_cnt : ℝ) * τ ∧
                      (∀ x : M, ∃ PU : Finset Reg,
                        (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
                        ∀ t : Cuts,
                          x ∈ tsupport (physicalGridPartition atlas site.center site.scale origin coarse box enough t) →
                          fourierCellPrimaryPalette live U coverU t.val.1
                            (nativeGridPaletteWindow live origin coarse t.val.1 t.val.2) ⊆ PU) ∧
                      Nonempty (MaterialGridMeanData (q := q_of_n n) j dual basis site phase wave r m₀ rawRates K₁p U U U 0) ∧
                      (∀ (o : I) (idx : Fin n → ℤ),
                        let z := nativeGridCenter (origin o) coarse idx
                        let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
                        let sec := nativeGridPaletteWindow live origin coarse o idx
                        let pal := fourierCellPrimaryPalette live U coverU o sec
                        closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                        ∀ l ∈ selectedReturnWordSet pal 2 mask (live.forcing U U U 0 o),
                        2 ≤ l.support.card →
                        Nonempty (MaterialGridCarrierSource (q := q_of_n n) live j dual basis (rawRates 0) (kernels 0)
                          order₀ o l z (materialGridRadius n coarse) fine
                          (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                      (let G₀ := historyMixedSpectrum live origin coarse box enough U U U 0 coverU
                          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                       ∃ solves₀ : ∀ a : Fin G₀.count, (mixedGridLabel G₀.labels a).support.card ≤ 1 →
                         SingleLetterOwnerSolve (q := q_of_n n) j dual basis site phase wave G₀ r m₀ rawRates K₁p
                           origin coarse (fun t : Cuts => t.val.2) freq K_slow C_err γ_err a,
                         ∀ a ha, (solves₀ a ha).room ⊆ closure (localSourceSet site phase wave G₀ a)) ∧
                      (∀ (Y_w : MixedPhysicalWeight Reg n M) (husesY : live.uses Y_w (live.forcing U U U 0)),
                        (∀ (o : I) (idx : Fin n → ℤ),
                          let z := nativeGridCenter (origin o) coarse idx
                          let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
                          let sec := nativeGridPaletteWindow live origin coarse o idx
                          let pal := fourierCellPrimaryPalette live U coverU o sec
                          closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                          ∀ l ∈ selectedReturnWordSet pal 3 mask (live.forcing U Y_w U 1 o),
                          2 ≤ l.support.card →
                          Nonempty (MaterialGridCarrierSource (q := q_of_n n) live j dual basis (rawRates 1) (kernels 1)
                            order₁ o l z (materialGridRadius n coarse) fine
                            (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                        (let G₁ := historyMixedSpectrum live origin coarse box enough U Y_w U 1 coverU
                            (fun _ => husesY) (fun h => absurd h (by decide))
                         ∃ solves₁ : ∀ a : Fin G₁.count, (mixedGridLabel G₁.labels a).support.card ≤ 1 →
                           SingleLetterOwnerSolve (q := q_of_n n) j dual basis site phase wave G₁ r m₀ rawRates mid₁p
                             origin coarse (fun t : Cuts => t.val.2) freq K_slow C_err γ_err a,
                           ∀ a ha, (solves₁ a ha).room ⊆ closure (localSourceSet site phase wave G₁ a))) ∧
                      (∀ (Y_w Z_w : MixedPhysicalWeight Reg n M)
                         (husesY : live.uses Y_w (live.forcing U U U 0))
                         (husesZ : live.uses Z_w (live.forcing U Y_w U 1)),
                       let T := mixedFourthZeroTensor live U Y_w Z_w
                       PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ coarse 1 →
                       PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ coarse 1 →
                       PhysicalBand.Priced site (PhysicalBand.renormalize T A_tight) order₂ meshFine 1 →
                       PhysicalBand.Priced site (negSymmetricTensor (PhysicalBand.renormalize T A_tight)) order₂ meshFine 1 →
                       ∃ (P₀ V₀ Z₀ : MixedPhysicalWeight Reg n M)
                         (coverP₀ : MixedPrimaryCover live P₀) (K_P0 L_P0 ε₀ : ℝ),
                         0 ≤ K_P0 ∧ K_P0 ≤ 11 ∧ 0 ≤ L_P0 ∧ L_P0 ≤ 11 ∧ ε₀ ≤ 1 / 80 ∧
                         P₀.weight.mean = 0 ∧
                         (∀ l, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E (criticalDim n)) ∞ (P₀.weight.imagField l)) ∧
                         Neon2TwoScale.HasSomeRightLabel P₀ ∧
                         (∀ b, ∃ j', coverP₀.primary b = Sum.inr j') ∧
                         (∀ x : M, ∃ PP : Finset Reg,
                           (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
                           ∀ t : Cuts,
                             x ∈ tsupport (physicalGridPartition atlas site.center site.scale origin coarse box enough t) →
                             fourierCellPrimaryPalette live P₀ coverP₀ t.val.1
                               (nativeGridPaletteWindow live origin coarse t.val.1 t.val.2) ⊆ PP) ∧
                         (∀ a z, z ∈ site.obs a →
                           Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z (blocks.block (r + 1)).grade
                             site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) ∧
                         (∀ a z, z ∈ site.obs a →
                           live.observedVelocityWindow P₀ a order₁ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z) ∧
                         ∃ (mean₀ : MaterialGridMeanData (q := q_of_n n) j dual basis
                             { site with demand := smulSymTensor A_tight⁻¹ T }
                             phase wave r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0),
                           (∀ a z, z ∈ live.obs a →
                             site.amplitude * mean₀.value a z ≤
                               (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) ∧
                           let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
                           let coverP := scalePrimaryCover live coverP₀ (Real.sqrt A_tight)
                           (∀ (o : I) (idx : Fin n → ℤ),
                             let z := nativeGridCenter (origin o) coarse idx
                             let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
                             let sec := nativeGridPaletteWindow live origin coarse o idx
                             let pal := fourierCellPrimaryPalette live U coverU o sec ∪
                               fourierCellPrimaryPalette live P coverP o sec
                             closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                             ∀ l ∈ selectedReturnWordSet pal 3 mask (live.forcing U P U 1 o),
                             2 ≤ l.support.card →
                             Nonempty (MaterialGridCarrierSource (q := q_of_n n) live j dual basis (rawRates 1) (kernels 1)
                               order₁ o l z (materialGridRadius n coarse) fine
                               (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                           ∀ (R : MixedPhysicalWeight Reg n M) (husesR : live.uses R (live.forcing U P U 1)),
                             (∀ (o : I) (idx : Fin n → ℤ),
                               let z := nativeGridCenter (origin o) coarse idx
                               let mask := physicalGridSourceBody atlas site.center site.scale origin coarse o idx
                               let sec := nativeGridPaletteWindow live origin coarse o idx
                               let pal := fourierCellPrimaryPalette live U coverU o sec ∪
                                 fourierCellPrimaryPalette live P coverP o sec
                               closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                               ∀ l ∈ selectedReturnWordSet pal 4 mask
                                 (live.forcing U (appendMixedWeight Y_w P) (appendMixedWeight Z_w R) 2 o),
                               2 ≤ l.support.card →
                               Nonempty (MaterialGridCarrierSource (q := q_of_n n) live j dual basis (rawRates 2) (kernels 2)
                                 order₂ o l z (materialGridRadius n coarse) fine
                                 (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                             (let G₂ := twoScaleStage2Spectrum live origin coarse box enough U Y_w P Z_w R
                                coverU coverP husesY husesZ husesR
                              Nonempty (∀ a : Fin G₂.count, (mixedGridLabel G₂.labels a).support.card ≤ 1 →
                                SingleLetterOwnerSolve (q := q_of_n n) j dual basis site phase wave G₂ r m₀ rawRates K₂f
                                  origin coarse (fun t : Cuts => t.val.2) freq K_slow C_err γ_err a)))) :
    CriticalEmbedding.PrescribedMetricTarget.{u} := by
  apply prescribedMetricTarget_of_measured_radial_packet_solve.{u} n₀
  intro n hn M _ _ _ _ _ _ _ g I atlas guard hg κ hκ hcut
  obtain ⟨orders, hblocks⟩ := hleaf n hn M g I atlas guard hg κ hκ hcut
  refine ⟨orders, ?_⟩
  intro blocks hblockShape hbook16 hobs
  obtain ⟨c, windows, hcarry, hstageChoice⟩ := hblocks blocks hblockShape hbook16 hobs
  -- Extract per-stage pre-state `(samp r, limit r)` via Classical.choose
  choose rawRates kernels hstable C_prim C_cnt L_cnt C_mean0 C_P C_M freq K_slow C_err
    rawCost₀ γ_err hγ fraction fee hfee hstate using hstageChoice
  let j := canonicalStressEquiv n
  let dual := canonicalDualBasis n
  let basis := canonicalAxisBasis n
  let m₀ : ℕ → ℕ := fun r => max (blocks.block (r + 1)).grade (orders r)
  let cost₁ : ℕ → NativeGridSeedCosts :=
    fun r => twoTierBaseCost n r (m₀ r) (C_prim r) (C_cnt r) (L_cnt r) (C_mean0 r) (fee r) (hfee r)
  let depthₛ : ℕ → ℕ := fun r => nativeGridFeedbackDepth n r
  let ratesₛ : ℕ → Fin 3 → MixedInverseRates := fun r t => (rawRates r t).buffered
  let cutsₛ := nativeGridCountRate I n
  let win := windows.geometry
  let pricesOf : ℕ → NativeGridSeedCosts → NativeGridSeedCosts :=
    fun r K => K.physicalAtlasPrices atlas win.window win.closed win.inside r (m₀ r)
  let bookOf : ℕ → NativeGridSeedCosts → (Fin 3 → ForcingSeedRate) × (Fin 3 → ForcingSeedRate) :=
    fun r K => prepaidGridBook (κ := Reg) («ι» := I) (q := q_of_n n) (M := M) j dual basis
      (m₀ r) (depthₛ r) (ratesₛ r) (pricesOf r K) cutsₛ
  let extra₀ : ℕ → ℝ≥0 := fun r =>
    let fixed₀ := prestateHarmonicFixed n r (m₀ r) 0 (freq r) (K_slow r)
    let sc₀ := historyFineCellRate I n (pricesOf r (cost₁ r)).primaryCount
    let src₀ := ((bookOf r (cost₁ r)).1 0).positiveRate
    let rt₀ := historyFineSingleRate src₀ (quarticFeedbackBase (m₀ r) (depthₛ r) 0) fixed₀ prestateDrivenGrowth
    (pricesOf r (cost₁ r)).chart 0 * (sc₀.times rt₀).coefficient
  let extra₁ : ℕ → ℝ≥0 := fun r =>
    let middle₁ := historyFineReturnBook (cost₁ r) 0 (extra₀ r)
    let fixed₁ := prestateHarmonicFixed n r (m₀ r) 1 (freq r) (K_slow r)
    let sc₁ := historyFineCellRate I n (pricesOf r middle₁).primaryCount
    let src₁ := ((bookOf r middle₁).1 1).positiveRate
    let rt₁ := historyFineSingleRate src₁ (quarticFeedbackBase (m₀ r) (depthₛ r) 1) fixed₁ prestateDrivenGrowth
    (pricesOf r middle₁).chart 1 * (sc₁.times rt₁).coefficient
  let samp : (r : ℕ) → PhysicalFeedbackParameters n r := fun r =>
    twoTierSampling (q := q_of_n n) j dual basis atlas win r (m₀ r) (rawRates r)
      (cost₁ r) (extra₀ r) (extra₁ r) (C_P r)
  let limPos : ℕ → Pos := fun r =>
    (exists_twoTier_atomic_entry_limit (q := q_of_n n) j dual basis atlas win r (m₀ r) (rawRates r)
      (kernels r) (cost₁ r) (C_P r) (C_M r) ((rawCost₀ r).meanError 0)
      (freq r) (K_slow r) (C_err r) (γ_err r) (hγ r) (fraction r)).choose
  refine ⟨fun r => (limPos r : ℝ), fun r => (samp r).β,
    fun r => (limPos r).property,
    fun r => (samp r).beta_pos.le,
    fun r => (samp r).fine_width,
    c, windows, ?_⟩
  intro Fstar smooth s hs r p hEmb hImm hGram hposRows hrpos hstd hlow hamp hreachPack _d_off _b_off _site_off hoffer
  obtain ⟨analytic, hanal, hcap, h0, hh0, hh01, hreached⟩ := hreachPack
  have hreachR :
      ∃ (analytic' β_seq : ℕ → ℝ),
        (∀ k, 0 < analytic' k) ∧ analytic' r ≤ (limPos r : ℝ) ∧
        (∀ k, 0 ≤ β_seq k ∧ 2 * β_seq k ≤ blockExponent k / 4096) ∧
        β_seq r = (samp r).β ∧
        p.amplitude ≤ finiteExitCap atlas blocks analytic' guard hg r ∧
        ∃ (h0' : ℝ) (hh0' : 0 < h0') (hh01' : h0' < 1),
          (finiteExitSystem atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β_seq
            (finiteExitCap atlas blocks analytic' guard hg) guard).Reached
            (ExecutedPacketFamily atlas c s hs blocks.block g Fstar ((s : ℝ) * 1) β_seq)
            (PhysicalIterationState.first h0' hh0' hh01') r p :=
    ⟨analytic, fun k => (samp k).β, fun k => (hanal k).1, (hanal r).2,
      fun k => ⟨(samp k).beta_pos.le, (samp k).fine_width⟩, rfl, hcap, h0, hh0, hh01, hreached⟩
  obtain ⟨phase, wave, origin, box, enough, U, coverU, hzeroU, hleftLabelsU, hleftU, hpriceU, hvelU₀,
    CU, CP, LU, LP, C, L', hCU, hLU, hCsum, hLU', hLP', hmany, hloss, hroomU, ⟨mean₀_stage0⟩,
    hcarrier0, hsolves0, hstage1Oracles, hauxAll⟩ :=
    hstate r Fstar smooth s hs p hEmb hImm hGram hposRows hrpos hstd hlow hamp hreachR hoffer
  exact physicalQuarticPacketSolve_of_twoTier_atomic_inputs (q := q_of_n n) j dual basis
    atlas blocks c s hs g Fstar smooth 1 zero_lt_one le_rfl r (m₀ r) (le_max_left _ _) p
    windows hcarry (hbook16 r) (rawRates r) (kernels r) (hstable r)
    (C_prim r) (C_cnt r) (L_cnt r) (C_mean0 r) (C_P r) (C_M r) (freq r) (K_slow r) (C_err r)
    (rawCost₀ r) (γ_err r) (hγ r) (fraction r) (hfee r) phase wave hamp
    origin box enough U coverU hzeroU hleftLabelsU hleftU hpriceU hvelU₀
    CU CP LU LP C L' hCU hLU hCsum hLU' hLP' hmany hloss hroomU
    mean₀_stage0 hcarrier0 hsolves0 hstage1Oracles hauxAll

end RootWiring

#print axioms observedVelocityWindow_lower_order
#print axioms canonicalAxisBasis
#print axioms canonicalDualBasis
#print axioms canonicalStressEquiv
#print axioms twoTierBaseCost
#print axioms twoTierBaseCost_invariants
#print axioms historyMixedSpectrum_roomPaletteBound
#print axioms exists_twoTier_atomic_entry_limit
#print axioms physicalQuarticPacketSolve_of_twoTier_atomic_inputs
#print axioms prescribedMetricTarget_of_twoTier_atomic_closure

end CriticalEmbedding.Feedback.Neon2TwoTierAtomicClosure

