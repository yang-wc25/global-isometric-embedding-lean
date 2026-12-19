import CriticalEmbedding.Feedback.Neon2StageAttenuationBridge
import CriticalEmbedding.Feedback.SpatialProjectedMask

/-!
# Arbitrary-Order Pointwise Letter Attenuation & Weighted Hermite Folded-Source Bridge (`Neon2HighOrderAttenuationBridge`)

Zero-`Coefficients/` bridge connecting our verified `Neon2LetterAttenuation` /
`Neon2StageAttenuationBridge` stack directly to W3's arbitrary-order `L₂` weighted Hermite solver
(`raw_driven_weighted_ownerSolve_of_room_and_folded_source`) with **ZERO `L₂`/`N_out`-growth in
any `h`-exponent** and **ZERO circularity** with Stage-A `par`:

1. **Section 1 — Scalar Chart Pullback & Owner-Chart Grid Mask Jet**:
   - `forcingJet_comp_chart`: general scalar/vector pullback of `ForcingJet N v` along a chart
     transition `R : X → X`.
   - `ownerMaskPullbackPrice`: pure pre-state price (`loss = 0`) for `G.ownerMask c o` at any
     owner chart `o`.
   - `ownerMask_forcingJet_at_any_owner`: delivers `ForcingJet N d Ω {x} (G.ownerMask c o) P_mask`
     at every `x ∈ tsupport (G.ownerMask c o) ∩ Ω ∩ site.obs o`.
2. **Section 2 — Loss-Bounded Rate Comparison & Exact W3 Attenuated Folded-Source Bridge**:
   - `forcingSeedRate_value_le_mul_positiveRate`: whenever `R.loss ≤ A.loss`,
     `R.value h δ τ deg ≤ (R.coefficient : ℝ) * A.positiveRate.value h δ τ deg` (zero division!).
   - `foldedPhysicalSeedRate_loss_le`: order-independent loss monotonicity for `foldedPhysicalSeedRate`.
   - `weightedHermiteFoldedSourceCoeff` & **`quarticFoldedSourceRows_attenuated_for_weighted_hermite`**:
     discharges ALL FOUR hypotheses (`ContDiffOn` of `extended.1/2` + pointwise `(1 + dist x c / d)^(-P_req)`
     attenuated `ForcingJet L₂ d Ω {x}` on `extended.1/2`) required by W3's
     `raw_driven_weighted_ownerSolve_of_room_and_folded_source`!
3. **Section 3 — Arbitrary-Order `N_out` Stage Attenuation Propagation (`A₀`, `A₁`, `A_R`)**:
   - `highOrderMultiRate`: `rate_in.times ⟨slotCoeff, 0⟩` — **ZERO `N_out`-growth in `h`-loss**!
   - `unattenuated_multiLetter_velocity_of_germ_highOrder` &
     `attenuated_multiLetter_velocity_of_germ_highOrder`: arbitrary-order `N_out` multi-letter germ
     readers at `N_in := N_out + 3 + depthₛ`.
   - **`stage_band0_highOrder_attenuated_return_window`** (`A₀` / `A₁` at arbitrary `N_out` on `d₀`)
     with `band0HighOrderAttenuatedRate_loss_le : outRate.loss ≤ (bookₛ.2 t.succ).loss`.
   - **`stage_cross_highOrder_attenuated_return_window`** (`A_R` at arbitrary `N_out` on `meshFine`)
     with `crossHighOrderAttenuatedRate_loss_le : outRate_R.loss ≤ (bookₛ.2 2).loss`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

open Set Function Metric Manifold IsManifold Bundle Filter GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal Manifold

namespace CriticalEmbedding.Feedback.Neon2HighOrderAttenuationBridge

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Phase1
open CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2StageAttenuationBridge
open CriticalEmbedding.Feedback.Neon2TwoScale

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance hoabDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance hoabDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance hoabChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance hoabChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Scalar Chart Pullback & Owner-Chart Grid Mask Jet -/

section OwnerMaskPullback

variable {«ι» Cut M : Type*} {n : ℕ} [Fintype «ι»] [DecidableEq «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "X" => E n

/-- General Faà di Bruno pullback of a `ForcingJet` along a smooth chart transition `R : X → X`
at a singleton observation `{z}`. -/
theorem forcingJet_comp_chart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {v : Pos} (hv : (v : ℝ) ≤ 1) {U O Z : Set X} {z : X}
    (openU : IsOpen U) (openO : IsOpen O) (center : z ∈ U) (R : X → X)
    (reg : ContDiffOn ℝ ∞ R U) (maps : MapsTo R U O) (sample : R z ∈ Z)
    (T : ℝ≥0) (tr : ∀ k, 1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k R z‖ ≤ (T : ℝ) ^ k)
    {f : X → V} {C : ℝ} (src : ForcingJet N v O Z f C) :
    let A : ℝ≥0 := ∑ k ∈ Finset.range (N + 1), (k.factorial : ℝ≥0) * T ^ k
    ForcingJet N v U {z} (f ∘ R) ((A : ℝ) * C) := by
  intro A
  have hA0 : 0 ≤ (A : ℝ) := A.2
  have smooth : ContDiffOn ℝ ∞ (f ∘ R) U := src.smooth.comp reg maps
  refine ⟨smooth, smooth.of_le (by simp), mul_nonneg hA0 src.budget.2.1, ?_⟩
  intro k hk y hy
  have yz : y = z := Set.mem_singleton_iff.mp hy
  subst y
  let B := C / (v : ℝ) ^ k
  have pos : 0 < (v : ℝ) ^ k := pow_pos v.property k
  have outer (p : ℕ) (hp : p ≤ k) : ‖iteratedFDerivWithin ℝ p f O (R z)‖ ≤ B := by
    rw [iteratedFDerivWithin_of_isOpen p openO (maps center)]
    apply (le_div_iff₀ pos).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.property.le hv hp) (norm_nonneg _)).trans
      (src.budget.2.2 p (hp.trans hk) _ sample)
  have bound := norm_iteratedFDerivWithin_comp_le src.smooth reg (n := k) (by simp)
    openO.uniqueDiffOn openU.uniqueDiffOn maps center (C := B) («D» := (T : ℝ)) outer
    (fun p h1 hp => by
      rw [iteratedFDerivWithin_of_isOpen p openU center]
      exact tr p h1 (hp.trans hk))
  have price : (k.factorial : ℝ) * (T : ℝ) ^ k ≤ (A : ℝ) := by
    have h1 := Finset.single_le_sum (f := fun p : ℕ => (p.factorial : ℝ≥0) * T ^ p)
      (fun _ _ => zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact_mod_cast h1
  calc
    (v : ℝ) ^ k * ‖iteratedFDeriv ℝ k (f ∘ R) z‖
        = (v : ℝ) ^ k * ‖iteratedFDerivWithin ℝ k (f ∘ R) U z‖ := by
          rw [iteratedFDerivWithin_of_isOpen k openU center]
    _ ≤ (v : ℝ) ^ k * ((k.factorial : ℝ) * B * (T : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left bound pos.le
    _ = ((k.factorial : ℝ) * (T : ℝ) ^ k) * C := by
          dsimp only [B]; field_simp [pos.ne']; ring
    _ ≤ (A : ℝ) * C := mul_le_mul_of_nonneg_right price src.budget.2.1

/-- Pure pre-state (`loss = 0`) cutoff pullback price for `G.ownerMask c o` in any owner chart `o`. -/
def ownerMaskPullbackPrice (A : BufferedScalarAtlas «ι» n M)
    (window : «ι» → Set M) (closed : ∀ i, IsClosed (window i))
    (inside : ∀ i, window i ⊆ (A.chart i).source) (N : ℕ) : ℝ≥0 :=
  let T := A.returnedVelocityTransition window closed inside N
  (∑ k ∈ Finset.range (N + 1), (k.factorial : ℝ≥0) * T ^ k) * carrierObservationCutoffPrice A N

/-- **Owner-Chart Grid Mask Jet**: at any `x ∈ tsupport (G.ownerMask c o) ∩ Ω ∩ site.obs o`,
pulls the native `carrierObservationCutoffPrice_spec` jet from `G.origin c` to any owner chart `o`
using the pure pre-state price `ownerMaskPullbackPrice`. -/
theorem ownerMask_forcingJet_at_any_owner
    [Fintype Cut] {U V Z : MixedPhysicalWeight Reg n M} {i : Fin 3}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (origin : «ι» → X) (mesh : Pos) (hmesh1 : (mesh : ℝ) ≤ 1)
    (cellIdx : Cut → Fin n → ℤ)
    (hmask : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (cellIdx c))
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (c : Cut) (o : «ι») (hpartSrc : tsupport (G.partition c) ⊆ (site.chart o).source)
    (N : ℕ) (d : Pos) (hd1 : (d : ℝ) ≤ 1) (hdMesh : (d : ℝ) ≤ (mesh : ℝ))
    (Ω : Set X) (hΩ : IsOpen Ω) (hΩtgt : Ω ⊆ (site.chart o).target)
    (x : X) (hxSupp : x ∈ tsupport (G.ownerMask c o)) (hxΩ : x ∈ Ω) (hxObs : x ∈ site.obs o) :
    let P_mask := ownerMaskPullbackPrice site.atlas site.window site.closed site.inside N
    ForcingJet N d Ω {x} (G.ownerMask c o) (P_mask : ℝ) := by
  intro P_mask
  let live := site.withMaterialPhases phase wave
  let s := G.origin c
  let e_o := site.chart o
  let e_s := site.chart s
  let R : X → X := (e_s : M → X) ∘ (e_o.symm : X → M)
  obtain ⟨hsuppEq, _, hsmGlobal, hlocEq⟩ := G.ownerMask_geometry c o hpartSrc
  have hxImg : x ∈ e_o '' tsupport (G.partition c) := hsuppEq ▸ hxSupp
  obtain ⟨p, hpSupp, hpEq⟩ := hxImg
  have hpMask : p ∈ tsupport (physicalGridMask site.atlas site.center site.scale origin mesh s (cellIdx c)) := by
    rwa [← hmask c]
  have hpPart : p ∈ tsupport (site.atlas.part s) :=
    physicalGridMask_tsupport site.atlas site.center site.scale origin mesh s (cellIdx c) hpMask
  have hpWin : p ∈ site.window s := hcarry s hpPart
  have hpSrcS : p ∈ e_s.source := site.atlas.subordinate s hpPart
  have hpSrcO : p ∈ e_o.source := hpartSrc hpSupp
  have hsymmEq : e_o.symm x = p := by rw [← hpEq]; exact e_o.left_inv hpSrcO
  have hRxEq : R x = e_s p := by dsimp only [R, comp_apply]; rw [hsymmEq]
  have hRxBody : R x ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh s (cellIdx c) := by
    rw [hRxEq]
    exact ⟨p, hpMask, rfl⟩
  have hRxTgt : R x ∈ e_s.target := by rw [hRxEq]; exact e_s.map_source hpSrcS
  -- Native cutoff jet on `e_s.target` at `{R x}`
  have hNative := (carrierObservationCutoffPrice_spec live N origin mesh hmesh1 s (cellIdx c) d hdMesh
    e_s.target e_s.open_target Subset.rfl (R x) hRxTgt hRxBody 0).1
  -- Open overlap neighborhood `U_loc ⊆ Ω` around `x`
  let U_loc : Set X := Ω ∩ (e_o.symm : X → M) ⁻¹' e_s.source
  have hUopen : IsOpen U_loc := by
    have h1 : IsOpen (e_o.target ∩ (e_o.symm : X → M) ⁻¹' e_s.source) :=
      e_o.isOpen_inter_preimage_symm e_s.open_source
    have heq : U_loc = Ω ∩ (e_o.target ∩ (e_o.symm : X → M) ⁻¹' e_s.source) := by
      ext y; constructor
      · intro hy; exact ⟨hy.1, hΩtgt hy.1, hy.2⟩
      · intro hy; exact ⟨hy.1, hy.2.2⟩
    rw [heq]; exact hΩ.inter h1
  have hxU : x ∈ U_loc := ⟨hxΩ, by change e_o.symm x ∈ e_s.source; rw [hsymmEq]; exact hpSrcS⟩
  have hRreg : ContDiffOn ℝ ∞ R U_loc :=
    (maximalTransition_contDiffOn
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart s) _ _)
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) _ _)).mono
      (fun y hy => ⟨hΩtgt hy.1, hy.2⟩)
  have hRmaps : MapsTo R U_loc e_s.target := fun y hy => e_s.map_source hy.2
  have hTransSpec := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N
  let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside N
  have hTr : ∀ k, 1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k R x‖ ≤ (T : ℝ) ^ k := by
    intro k hk1 hkN
    exact hTransSpec.2 site.center site.scale site.smallScale s o x hxObs
      (by change e_o.symm x ∈ site.window s; rw [hsymmEq]; exact hpWin)
      k hk1 (by omega)
  have hPull := forcingJet_comp_chart hd1 hUopen e_s.open_target hxU R hRreg hRmaps
    (Set.mem_singleton (R x)) T hTr hNative
  -- On `U_loc`, `G.ownerMask c o` agrees with `(physicalGridMask ... ∘ e_s.symm) ∘ R`
  have hEqOn : EqOn (G.ownerMask c o)
      ((physicalGridMask site.atlas site.center site.scale origin mesh s (cellIdx c) ∘ (e_s.symm : X → M)) ∘ R)
      U_loc := by
    intro y hy
    have h1 : G.ownerMask c o y = G.partition c (e_o.symm y) :=
      (hlocEq y (hΩtgt hy.1)).eq_of_nhds
    have h2 : e_s.symm (R y) = e_o.symm y := e_s.left_inv hy.2
    change G.ownerMask c o y =
      physicalGridMask site.atlas site.center site.scale origin mesh s (cellIdx c) (e_s.symm (R y))
    rw [h1, hmask c, h2]
  have hMaskU := hPull.congr hUopen (Set.singleton_subset_iff.mpr hxU) hEqOn
  have hPriceEq : ((∑ k ∈ Finset.range (N + 1), (k.factorial : ℝ≥0) * T ^ k : ℝ≥0) : ℝ) *
      (carrierObservationCutoffPrice site.atlas N : ℝ) = (P_mask : ℝ) := by
    dsimp only [P_mask, ownerMaskPullbackPrice, T]
    push_cast; rfl
  change ForcingJet N d U_loc {x} (G.ownerMask c o)
    (((∑ k ∈ Finset.range (N + 1), (k.factorial : ℝ≥0) * T ^ k : ℝ≥0) : ℝ) *
      (carrierObservationCutoffPrice site.atlas N : ℝ)) at hMaskU
  rw [hPriceEq] at hMaskU
  -- Lift `ForcingJet` from open neighborhood `U_loc` to `Ω` (global smoothness from `ownerMask_geometry`)
  refine ⟨hsmGlobal.contDiffOn, (hsmGlobal.contDiffOn).of_le (by simp), P_mask.2, ?_⟩
  intro k hk y hy
  exact hMaskU.budget.2.2 k hk y hy

end OwnerMaskPullback

/-! ## Section 2: Loss-Bounded Rate Comparison & Exact W3 Attenuated Folded-Source Bridge -/

section WeightedHermiteFoldedSource

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- **Division-free loss comparison**: because `A.positiveRate.coefficient = 1 + A.coefficient ≥ 1`,
any `R` with `R.loss ≤ A.loss` satisfies `R.value ≤ R.coefficient * A.positiveRate.value`! -/
theorem forcingSeedRate_value_le_mul_positiveRate
    (R A : ForcingSeedRate) (hloss : R.loss ≤ A.loss)
    {h δ τ : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ) (deg : ℕ) :
    R.value h δ τ deg ≤ (R.coefficient : ℝ) * A.positiveRate.value h δ τ deg := by
  unfold ForcingSeedRate.value ForcingSeedRate.positiveRate
  have hpow : h ^ (-(R.loss : ℝ) * τ) ≤ h ^ (-(A.loss : ℝ) * τ) := by
    apply Real.rpow_le_rpow_of_exponent_ge hh h1
    have hL : (R.loss : ℝ) ≤ (A.loss : ℝ) := by exact_mod_cast hloss
    nlinarith only [hL, hτ]
  have hcoeff : (1 : ℝ) ≤ ((1 + A.coefficient : ℝ≥0) : ℝ) := by
    push_cast; linarith only [A.coefficient.2]
  have hδnn : 0 ≤ δ ^ (-3 * (deg : ℝ) / 2) := Real.rpow_nonneg hδ.le _
  have hpowNN : 0 ≤ h ^ (-(A.loss : ℝ) * τ) := Real.rpow_nonneg hh.le _
  calc
    (R.coefficient : ℝ) * h ^ (-(R.loss : ℝ) * τ) * δ ^ (-3 * (deg : ℝ) / 2)
        ≤ (R.coefficient : ℝ) * h ^ (-(A.loss : ℝ) * τ) * δ ^ (-3 * (deg : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow R.coefficient.2) hδnn
    _ = (R.coefficient : ℝ) * (1 * h ^ (-(A.loss : ℝ) * τ) * δ ^ (-3 * (deg : ℝ) / 2)) := by ring
    _ ≤ (R.coefficient : ℝ) * (((1 + A.coefficient : ℝ≥0) : ℝ) * h ^ (-(A.loss : ℝ) * τ) * δ ^ (-3 * (deg : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hpowNN) hδnn)
            R.coefficient.2

/-- **Order-independent loss monotonicity for `foldedPhysicalSeedRate`**: for ANY two orders
`L₂ N : ℕ` and any stage `i : Fin 3`, if `cut.loss = 0` and `(P₁, P₂, P₃)` have losses bounded by
`(R₁, R₂, R₃)` at active slots `≤ i`, then
`(foldedPhysicalSeedRate j L₂ 1 cut P₁ P₂ P₃ i).loss ≤ (foldedPhysicalSeedRate j N 1 cut' R₁ R₂ R₃ i).loss`! -/
theorem foldedPhysicalSeedRate_loss_le
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (L₂ N : ℕ)
    (cut cut' P₁ P₂ P₃ R₁ R₂ R₃ : ForcingSeedRate) (i : Fin 3)
    (hcut : cut.loss = 0)
    (h1 : P₁.loss ≤ R₁.loss) (h2 : 1 ≤ i.val → P₂.loss ≤ R₂.loss) (h3 : 2 ≤ i.val → P₃.loss ≤ R₃.loss) :
    (foldedPhysicalSeedRate j L₂ 1 cut P₁ P₂ P₃ i).loss ≤
      (foldedPhysicalSeedRate j N 1 cut' R₁ R₂ R₃ i).loss := by
  have hgram : (quarticGramSeedRate L₂ P₁ P₂ P₃ i).loss ≤ (quarticGramSeedRate N R₁ R₂ R₃ i).loss := by
    fin_cases i
    · change (0 + P₁.loss) + P₁.loss ≤ (0 + R₁.loss) + R₁.loss
      simp only [zero_add]; exact add_le_add h1 h1
    · have h2' := h2 (by decide)
      change max ((0 + P₁.loss) + P₂.loss) ((0 + P₂.loss) + P₁.loss) ≤
        max ((0 + R₁.loss) + R₂.loss) ((0 + R₂.loss) + R₁.loss)
      simp only [zero_add]
      exact max_le_max (add_le_add h1 h2') (add_le_add h2' h1)
    · have h2' := h2 (by decide)
      have h3' := h3 (by decide)
      change max (max ((0 + P₁.loss) + P₃.loss) ((0 + P₃.loss) + P₁.loss)) ((0 + P₂.loss) + P₂.loss) ≤
        max (max ((0 + R₁.loss) + R₃.loss) ((0 + R₃.loss) + R₁.loss)) ((0 + R₂.loss) + R₂.loss)
      simp only [zero_add]
      exact max_le_max (max_le_max (add_le_add h1 h3') (add_le_add h3' h1)) (add_le_add h2' h2')
  change (0 + cut.loss) + max (quarticGramSeedRate L₂ P₁ P₂ P₃ i).loss (quarticGramSeedRate L₂ P₁ P₂ P₃ i).loss ≤
    (0 + cut'.loss) + max (quarticGramSeedRate N R₁ R₂ R₃ i).loss (quarticGramSeedRate N R₁ R₂ R₃ i).loss
  rw [hcut, zero_add, zero_add, max_self, max_self]
  exact le_add_of_nonneg_of_le (zero_le : (0 : ℝ≥0) ≤ cut'.loss) hgram

/-- Pure pre-state folded-source row constant `C_row` matching W3's
`raw_driven_weighted_ownerSolve_of_room_and_folded_source`! -/
def weightedHermiteFoldedSourceCoeff
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (L₂ : ℕ) (P_U P_V P_Z : ForcingSeedRate) (i : Fin 3) (C_U C_V C_Z : ℝ) : ℝ :=
  let cut := ForcingSeedRate.fixed (ownerMaskPullbackPrice atlas win.window win.closed win.inside L₂)
  let rate := foldedPhysicalSeedRate j L₂ 1 cut P_U P_V P_Z i
  (2 * max C_U (max C_V C_Z)) * (rate.coefficient : ℝ)

omit [T2Space M] [CompactSpace M] in
theorem weightedHermiteFoldedSourceCoeff_nonneg
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (L₂ : ℕ) (P_U P_V P_Z : ForcingSeedRate) (i : Fin 3) {C_U C_V C_Z : ℝ} (hCU : 0 ≤ C_U) :
    0 ≤ weightedHermiteFoldedSourceCoeff j atlas win L₂ P_U P_V P_Z i C_U C_V C_Z := by
  unfold weightedHermiteFoldedSourceCoeff
  have hmax : 0 ≤ max C_U (max C_V C_Z) := hCU.trans (le_max_left _ _)
  exact mul_nonneg (by linarith only [hmax]) (NNReal.coe_nonneg _)

/-- **Exact W3 Attenuated Folded-Source Bridge (`quarticFoldedSourceRows_attenuated_for_weighted_hermite`)**:
Discharges ALL FOUR folded-source hypotheses of W3's
`raw_driven_weighted_ownerSolve_of_room_and_folded_source` (`Neon2WeightedHermiteClosure.lean:2170–2177`):
1. `ContDiffOn ℝ ∞ extended.1 (P_win ∩ e.target)`,
2. `ContDiffOn ℝ ∞ extended.2 (P_win ∩ e.target)`,
3. `∀ x ∈ tsupport (G.ownerMask cell o), ForcingJet L₂ d (P_win ∩ e.target) {x} extended.1 (C_row * src_val / (1 + dist x c / d) ^ P_req)`,
4. `∀ x ∈ tsupport (G.ownerMask cell o), ForcingJet L₂ d (P_win ∩ e.target) {x} extended.2 (C_row * src_val / (1 + dist x c / d) ^ P_req)`,
using ONLY `LetterAttenuatedVelocityWindow` of `(U, V, Z)` at `(L₂, P_req, d)` with loss-bounded
rates `P_U, P_V, P_Z` (`P_k.loss ≤ (book.2 k).loss`)! -/
theorem quarticFoldedSourceRows_attenuated_for_weighted_hermite
    [Fintype Cut]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (origin : «ι» → X) (mesh : Pos) (hmesh1 : (mesh : ℝ) ≤ 1)
    (cellIdx : Cut → Fin n → ℤ)
    (hmask : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (cellIdx c))
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (cell : Cut) (o : «ι») (hpartSrc : tsupport (G.partition cell) ⊆ (site.chart o).source)
    (key : Reg) (k : ℤ) (hk_pos : 0 < k)
    (L₂ P_req : ℕ) (d : Pos) (hd1 : (d : ℝ) ≤ 1) (hdMesh : (d : ℝ) ≤ (mesh : ℝ))
    (P_win : Set X) (hPwinOpen : IsOpen P_win)
    (c : X)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (hkeyOwn : keyOwner key = o) (hkeyCtr : keyCenter key = c) (hkeyScl : keyScale key = d)
    (hsuppInWin : tsupport (G.ownerMask cell o) ⊆ P_win ∩ (site.chart o).target)
    (hsuppObs : ∀ x ∈ tsupport (G.ownerMask cell o), x ∈ site.obs o)
    (P_U P_V P_Z : ForcingSeedRate) {C_U C_V C_Z : ℝ}
    (hCU : 0 ≤ C_U) (hCV : 0 ≤ C_V) (hCZ : 0 ≤ C_Z) :
    let live := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let depthG := nativeGridFeedbackDepth n r
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates costBook
    let τ := par.β + par.η
    let rates := fun t : Fin 3 => (rawRates t).buffered
    let prices := costBook.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j dual basis m₀ depthG rates prices (nativeGridCountRate «ι» n)
    let src_val := (book.1 i).positiveRate.value site.amplitude site.δ τ i.val
    let e := site.chart o
    let kU := U.carriers (live.phase o) (live.wavelength o)
    let kV := V.carriers (live.phase o) (live.wavelength o)
    let kZ := Z.carriers (live.phase o) (live.wavelength o)
    let extended := quarticFoldedSourceRows j kU kV kZ e e (Finsupp.single key k) i (G.ownerMask cell o)
    let C_row := weightedHermiteFoldedSourceCoeff j site.atlas win L₂ P_U P_V P_Z i C_U C_V C_Z
    P_U.loss ≤ (book.2 0).loss →
    (1 ≤ i.val → P_V.loss ≤ (book.2 1).loss) →
    (2 ≤ i.val → P_Z.loss ≤ (book.2 2).loss) →
    (∀ x ∈ tsupport (G.ownerMask cell o),
      LetterAttenuatedVelocityWindow live U o L₂ P_req d P_U τ 0 keyOwner keyCenter keyScale key C_U x) →
    (1 ≤ i.val → ∀ x ∈ tsupport (G.ownerMask cell o),
      LetterAttenuatedVelocityWindow live V o L₂ P_req d P_V τ 1 keyOwner keyCenter keyScale key C_V x) →
    (2 ≤ i.val → ∀ x ∈ tsupport (G.ownerMask cell o),
      LetterAttenuatedVelocityWindow live Z o L₂ P_req d P_Z τ 2 keyOwner keyCenter keyScale key C_Z x) →
    ContDiffOn ℝ ∞ extended.1 (P_win ∩ e.target) ∧
    ContDiffOn ℝ ∞ extended.2 (P_win ∩ e.target) ∧
    (∀ x ∈ tsupport (G.ownerMask cell o),
      ForcingJet L₂ d (P_win ∩ e.target) {x} extended.1
        (C_row * src_val / (1 + dist x c / (d : ℝ)) ^ P_req)) ∧
    (∀ x ∈ tsupport (G.ownerMask cell o),
      ForcingJet L₂ d (P_win ∩ e.target) {x} extended.2
        (C_row * src_val / (1 + dist x c / (d : ℝ)) ^ P_req)) := by
  classical
  intro live win depthG par τ rates prices book src_val e kU kV kZ extended C_row
    hLU hLV hLZ hUatt hVatt hZatt
  let Ω : Set X := P_win ∩ e.target
  have hΩopen : IsOpen Ω := hPwinOpen.inter e.open_target
  have hΩtgt : Ω ⊆ e.target := Set.inter_subset_right
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hτnn : 0 ≤ τ := add_nonneg par.beta_pos.le par.eta_pos.le
  have hkeyMem : key ∈ (Finsupp.single key k).support :=
    Finsupp.mem_support_iff.mpr (by simp [hk_pos.ne'])
  let P_mask := ownerMaskPullbackPrice site.atlas site.window site.closed site.inside L₂
  let cut := ForcingSeedRate.fixed P_mask
  let rate_L2 := foldedPhysicalSeedRate j L₂ 1 cut P_U P_V P_Z i
  have hLossLe : rate_L2.loss ≤ (book.1 i).loss := by
    dsimp only [book]
    rw [prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j dual basis m₀ depthG rates prices (nativeGridCountRate «ι» n) i]
    exact foldedPhysicalSeedRate_loss_le j L₂ (quarticFeedbackSourceOrder m₀ depthG i)
      cut (prices.mask i) P_U P_V P_Z (book.2 0) (book.2 1) (book.2 2) i rfl hLU hLV hLZ
  have hRateValLe : rate_L2.value site.amplitude site.δ τ i.val ≤
      (rate_L2.coefficient : ℝ) * src_val :=
    forcingSeedRate_value_le_mul_positiveRate rate_L2 (book.1 i) hLossLe
      site.positive site.small hδpos hτnn i.val
  have hCrowNN : 0 ≤ C_row :=
    weightedHermiteFoldedSourceCoeff_nonneg j site.atlas win L₂ P_U P_V P_Z i hCU
  have hSrcNN : 0 ≤ src_val :=
    (book.1 i).positiveRate.value_nonneg site.positive.le hδpos.le τ i.val
  -- Local attenuated `ForcingJet` on an open neighborhood `O_x ⊆ Ω` at every `x ∈ tsupport (G.ownerMask cell o)`
  have hLocal (x : X) (hxSupp : x ∈ tsupport (G.ownerMask cell o)) :
      ∃ O_x : Set X, IsOpen O_x ∧ x ∈ O_x ∧ O_x ⊆ Ω ∧
        ForcingJet L₂ d O_x {x} extended.1 (C_row * src_val / (1 + dist x c / (d : ℝ)) ^ P_req) ∧
        ForcingJet L₂ d O_x {x} extended.2 (C_row * src_val / (1 + dist x c / (d : ℝ)) ^ P_req) := by
    have hxΩ : x ∈ Ω := hsuppInWin hxSupp
    have hxTgt : x ∈ e.target := hΩtgt hxΩ
    have hxObs : x ∈ site.obs o := hsuppObs x hxSupp
    have hMaskJet : ForcingJet L₂ d Ω {x} (G.ownerMask cell o) (P_mask : ℝ) :=
      ownerMask_forcingJet_at_any_owner site phase wave G origin mesh hmesh1 cellIdx hmask hcarry
        cell o hpartSrc L₂ d hd1 hdMesh Ω hΩopen hΩtgt x hxSupp hxΩ hxObs
    have hMaskPays : cut.Pays site.amplitude site.δ τ 0 (P_mask : ℝ) :=
      ForcingSeedRate.fixed_pays P_mask.2 le_rfl
    let w_x : ℝ := (1 + dist x c / (d : ℝ)) ^ P_req
    have hwPos : 0 < w_x := pow_pos (by
      have h0 : 0 ≤ dist x c / (d : ℝ) := div_nonneg dist_nonneg d.property.le
      linarith) P_req
    have hwEq : (keyAttenWeight live keyOwner keyCenter keyScale key ((live.chart o).symm x)) ^ P_req = w_x := by
      unfold keyAttenWeight
      have hsrc : (live.chart o).symm x ∈ (live.chart (keyOwner key)).source := by
        rw [hkeyOwn]; exact e.map_target hxTgt
      have hright : (live.chart o) ((live.chart o).symm x) = x := e.right_inv hxTgt
      simp only [hsrc, ↓reduceIte, hkeyOwn, hkeyCtr, hkeyScl, hright, w_x]
    obtain ⟨O_U, f_U, hOU, hxU, _, htabU, hpaysU, hattU⟩ := hUatt x hxSupp
    have hVpack : ∃ (O_V : Set X) (f_V : Option (Fin V.weight.count) → ℝ),
        IsOpen O_V ∧ x ∈ O_V ∧
        (1 ≤ i.val →
          FullVelocityJetTable (WeightCarrierTable.integer V.weight V.label (live.phase o) (live.wavelength o))
            e L₂ d O_V {x} f_V ∧
          P_V.Pays site.amplitude site.δ τ 1 (∑ l, f_V l) ∧
          w_x * (∑ l ∈ Finset.univ.filter (fun l => key ∈ (V.label l).support), f_V (some l)) ≤
            C_V * P_V.value site.amplitude site.δ τ 1) := by
      by_cases h1 : 1 ≤ i.val
      · obtain ⟨O_V, f_V, hOV, hxV, _, htabV, hpaysV, hattV⟩ := hVatt h1 x hxSupp
        rw [hwEq] at hattV
        exact ⟨O_V, f_V, hOV, hxV, fun _ => ⟨htabV, hpaysV, hattV⟩⟩
      · exact ⟨Set.univ, fun _ => 0, isOpen_univ, mem_univ _, fun h => absurd h h1⟩
    have hZpack : ∃ (O_Z : Set X) (f_Z : Option (Fin Z.weight.count) → ℝ),
        IsOpen O_Z ∧ x ∈ O_Z ∧
        (2 ≤ i.val →
          FullVelocityJetTable (WeightCarrierTable.integer Z.weight Z.label (live.phase o) (live.wavelength o))
            e L₂ d O_Z {x} f_Z ∧
          P_Z.Pays site.amplitude site.δ τ 2 (∑ l, f_Z l) ∧
          w_x * (∑ l ∈ Finset.univ.filter (fun l => key ∈ (Z.label l).support), f_Z (some l)) ≤
            C_Z * P_Z.value site.amplitude site.δ τ 2) := by
      by_cases h2 : 2 ≤ i.val
      · obtain ⟨O_Z, f_Z, hOZ, hxZ, _, htabZ, hpaysZ, hattZ⟩ := hZatt h2 x hxSupp
        rw [hwEq] at hattZ
        exact ⟨O_Z, f_Z, hOZ, hxZ, fun _ => ⟨htabZ, hpaysZ, hattZ⟩⟩
      · exact ⟨Set.univ, fun _ => 0, isOpen_univ, mem_univ _, fun h => absurd h h2⟩
    obtain ⟨O_V, f_V, hOV, hxV, hVspec⟩ := hVpack
    obtain ⟨O_Z, f_Z, hOZ, hxZ, hZspec⟩ := hZpack
    let O_x : Set X := Ω ∩ (O_U ∩ (O_V ∩ O_Z))
    have hOxOpen : IsOpen O_x := hΩopen.inter (hOU.inter (hOV.inter hOZ))
    have hxOx : x ∈ O_x := ⟨hxΩ, hxU, hxV, hxZ⟩
    have hsubΩ : O_x ⊆ Ω := Set.inter_subset_left
    have hsubU : O_x ⊆ O_U := Set.inter_subset_right.trans Set.inter_subset_left
    have hsubV : O_x ⊆ O_V := Set.inter_subset_right.trans (Set.inter_subset_right.trans Set.inter_subset_left)
    have hsubZ : O_x ⊆ O_Z := Set.inter_subset_right.trans (Set.inter_subset_right.trans Set.inter_subset_right)
    have hsing : ({x} : Set X) ⊆ O_x := Set.singleton_subset_iff.mpr hxOx
    have hself := sameChart_seed_transition e O_x (hsubΩ.trans hΩtgt)
    let R_id := (e : M → X) ∘ (e.symm : X → M)
    have him : R_id '' ({x} : Set X) = {x} := by
      dsimp only [R_id]
      rw [Set.image_singleton, (hself.2.2 x hxOx).1]
    rw [hwEq] at hattU
    have hfold := quarticFoldedSourceRows_attenuated_seed j kU kV kZ e e hkeyMem i (G.ownerMask cell o)
      L₂ d hd1 O_x O_x {x} (tsupport (G.ownerMask cell o)) hOxOpen hOxOpen hsing f_U f_V f_Z 1 (P_mask : ℝ)
      (hMaskJet.restrict_domain hsubΩ)
      (fun y _ hout => (notMem_tsupport_iff_eventuallyEq.mp hout).eq_of_nhds)
      cut P_U P_V P_Z site.positive site.small hδpos hτnn hwPos.le hCU hCV hCZ hMaskPays
      hself.1 hself.2.1 (fun y hy k' k1 _ => (hself.2.2 y (hsing hy)).2 k' k1)
      (by
        change FullVelocityJetTable _ e L₂ d O_x (R_id '' {x}) f_U
        rw [him]
        exact fun l => ⟨(htabU l).1.restrict_domain hsubU, (htabU l).2.restrict_domain hsubU⟩)
      hpaysU
      (by rw [sum_filter_option_slotLabel_eq]; exact hattU)
      (fun h1 => ⟨by
        change FullVelocityJetTable _ e L₂ d O_x (R_id '' {x}) f_V
        rw [him]
        exact fun l => ⟨((hVspec h1).1 l).1.restrict_domain hsubV, ((hVspec h1).1 l).2.restrict_domain hsubV⟩,
        (hVspec h1).2.1,
        by rw [sum_filter_option_slotLabel_eq]; exact (hVspec h1).2.2⟩)
      (fun h2 => ⟨by
        change FullVelocityJetTable _ e L₂ d O_x (R_id '' {x}) f_Z
        rw [him]
        exact fun l => ⟨((hZspec h2).1 l).1.restrict_domain hsubZ, ((hZspec h2).1 l).2.restrict_domain hsubZ⟩,
        (hZspec h2).2.1,
        by rw [sum_filter_option_slotLabel_eq]; exact (hZspec h2).2.2⟩)
    let Q := quarticSourcePrice kU kV kZ L₂ f_U f_V f_Z
    let seedX : ℝ := (2 : ℝ) ^ L₂ * (P_mask : ℝ) *
      (‖integerFeedbackStressRead j‖ * (forcingTransitionPrice (1 : ℝ) L₂ *
        (Q (Finsupp.single key k) i + Q (-Finsupp.single key k) i)))
    have hCallNN : 0 ≤ 2 * max C_U (max C_V C_Z) := by
      have : 0 ≤ max C_U (max C_V C_Z) := hCU.trans (le_max_left _ _)
      linarith only [this]
    have hseedLe : seedX ≤ C_row * src_val / w_x := by
      rw [le_div_iff₀ hwPos, mul_comm]
      calc
        w_x * seedX ≤ (2 * max C_U (max C_V C_Z)) * rate_L2.value site.amplitude site.δ τ i.val := hfold.2.2
        _ ≤ (2 * max C_U (max C_V C_Z)) * ((rate_L2.coefficient : ℝ) * src_val) :=
              mul_le_mul_of_nonneg_left hRateValLe hCallNN
        _ = C_row * src_val := by dsimp only [C_row, weightedHermiteFoldedSourceCoeff, rate_L2, cut, P_mask]; ring
    have hJ1 : ForcingJet L₂ d O_x {x} extended.1 (C_row * src_val / w_x) :=
      ⟨hfold.1.1, hfold.1.1.of_le (by simp), div_nonneg (mul_nonneg hCrowNN hSrcNN) hwPos.le,
        fun l hl y hy => (hfold.1.2.2.2 l hl y hy).1.trans hseedLe⟩
    have hJ2 : ForcingJet L₂ d O_x {x} extended.2 (C_row * src_val / w_x) :=
      ⟨hfold.1.2.1, hfold.1.2.1.of_le (by simp), div_nonneg (mul_nonneg hCrowNN hSrcNN) hwPos.le,
        fun l hl y hy => (hfold.1.2.2.2 l hl y hy).2.trans hseedLe⟩
    exact ⟨O_x, hOxOpen, hxOx, hsubΩ, hJ1, hJ2⟩
  -- Global `ContDiffOn ℝ ∞` on ALL of `Ω = P_win ∩ e.target` (smooth near support, locally zero off support!)
  have hSmAll : ContDiffOn ℝ ∞ extended.1 Ω ∧ ContDiffOn ℝ ∞ extended.2 Ω := by
    have hAt (y : X) (hy : y ∈ Ω) : ContDiffAt ℝ ∞ extended.1 y ∧ ContDiffAt ℝ ∞ extended.2 y := by
      by_cases hsup : y ∈ tsupport (G.ownerMask cell o)
      · obtain ⟨O_y, hOy, hyOy, _, hJ1, hJ2⟩ := hLocal y hsup
        exact ⟨hJ1.smooth.contDiffAt (hOy.mem_nhds hyOy), hJ2.smooth.contDiffAt (hOy.mem_nhds hyOy)⟩
      · have hzeroMask : G.ownerMask cell o =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hsup
        have hzero1 : extended.1 =ᶠ[𝓝 y] 0 := by
          filter_upwards [hzeroMask] with z hz
          simp only [extended, quarticFoldedSourceRows, Pi.zero_apply] at hz ⊢
          rw [hz, zero_smul]
        have hzero2 : extended.2 =ᶠ[𝓝 y] 0 := by
          filter_upwards [hzeroMask] with z hz
          simp only [extended, quarticFoldedSourceRows, Pi.zero_apply] at hz ⊢
          rw [hz, zero_smul]
        exact ⟨contDiffAt_const.congr_of_eventuallyEq hzero1, contDiffAt_const.congr_of_eventuallyEq hzero2⟩
    exact ⟨fun y hy => (hAt y hy).1.contDiffWithinAt, fun y hy => (hAt y hy).2.contDiffWithinAt⟩
  refine ⟨hSmAll.1, hSmAll.2, fun x hxSupp => ?_, fun x hxSupp => ?_⟩
  · obtain ⟨O_x, _, _, _, hJ1, _⟩ := hLocal x hxSupp
    exact ⟨hSmAll.1, hSmAll.1.of_le (by simp), hJ1.budget.2.1, hJ1.budget.2.2⟩
  · obtain ⟨O_x, _, _, _, _, hJ2⟩ := hLocal x hxSupp
    exact ⟨hSmAll.2, hSmAll.2.of_le (by simp), hJ2.budget.2.1, hJ2.budget.2.2⟩

end WeightedHermiteFoldedSource

/-! ## Section 3: Arbitrary-Order `N_out` Stage Attenuation Propagation (`A₀`, `A₁`, `A_R`) -/

section HighOrderStageAttenuation

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => E n
local notation "Word" => MixedIntegerWord Reg «ι» S (E n) n q
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- **Zero-loss arbitrary-order multi-letter return rate**: `subsetGermReturn_spec_nonneg` bounds
`fee ≤ slot.coefficient * δ ^ (-3 / 2) * seedZ` with **ZERO `h ^ (-loss * τ)` factor**, so
`highOrderMultiRate rate_in slotCoeff = rate_in.times ⟨slotCoeff, 0⟩` preserves `loss = rate_in.loss`
for EVERY output order `N_out : ℕ`! -/
def highOrderMultiRate (rate_in : ForcingSeedRate) (slotCoeff : ℝ≥0) : ForcingSeedRate :=
  rate_in.times ⟨slotCoeff, 0⟩

theorem highOrderMultiRate_loss (rate_in : ForcingSeedRate) (slotCoeff : ℝ≥0) :
    (highOrderMultiRate rate_in slotCoeff).loss = rate_in.loss := by
  change rate_in.loss + 0 = rate_in.loss
  exact add_zero _

/-- Unattenuated arbitrary-order `N_out` multi-letter germ reader (for active modes NOT carrying `key`). -/
theorem unattenuated_multiLetter_velocity_of_germ_highOrder
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (R : MixedInverseRates) (N_out depthₛ : ℕ) (det : ℝ≥0)
    {U V Z : Weight} {i : Fin 3}
    (W_out : Weight) (a : Fin W_out.weight.count)
    (base : Word) (mask : X → ℝ)
    (cut R₁ R₂ R₃ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (hphase : (WeightCarrierTable.integer W_out.weight W_out.label
      ((site.withMaterialPhases phase wave).phase base.source)
      ((site.withMaterialPhases phase wave).wavelength base.source)).phase a =
      materialIntegerPhase base.label base.phase base.wavelength) :
    let live := site.withMaterialPhases phase wave
    let N_in := N_out + 3 + depthₛ
    let D_hi := base.prepaidMaterialCell j live U V Z i mask N_in cut R₁ R₂ R₃ τ
    let e := site.chart D_hi.source
    let T := WeightCarrierTable.integer W_out.weight W_out.label (live.phase D_hi.source) (live.wavelength D_hi.source)
    let ell : Pos := ⟨Real.sqrt (site.amplitude ^ D_hi.exponent),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let ret := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis R N_out depthₛ det
    let rate_in := foldedPhysicalSeedRate j N_in 1 cut R₁ R₂ R₃ i
    let multiRate := highOrderMultiRate rate_in ret.2.coefficient
    site.δ ≤ site.amplitude ^ D_hi.exponent →
    site.amplitude ^ D_hi.exponent ≤ 1 →
    site.δ ^ (1 / 2 : ℝ) ≤ (det : ℝ) * D_hi.determinant →
    ret.1 * (site.amplitude ^ D_hi.exponent / (Real.sqrt (site.amplitude ^ D_hi.exponent) * D_hi.determinant)) ≤ 1 →
    R.words j β basis D_hi e site.G site.slope site.amplitude N_in →
    (∀ y ∈ D_hi.domain, y ∉ D_hi.outerBody → mask y = 0) →
    (∀ y ∈ D_hi.domain, ∀ c : Fin (criticalDim n),
      let geo := D_hi.geometry j e site.G site.slope site.amplitude
      let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D_hi.forcing d.val).1
      let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D_hi.forcing d.val).2
      (fun x => (W_out.weight.realField a (e.symm x) c : ℂ) +
        Complex.I * (W_out.weight.imagField a (e.symm x) c : ℂ)) =ᶠ[𝓝 y]
        fun x => T.phase a x * integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x) →
    ∀ z_a : X, z_a ∈ D_hi.samples →
    ∀ (maskFee : ℝ),
      ForcingJet N_in ell D_hi.domain {z_a} mask maskFee →
      cut.Pays site.amplitude site.δ τ 0 maskFee →
      live.observedVelocityWindow U D_hi.source N_in ell R₁ τ 0 z_a →
      (1 ≤ i.val → live.observedVelocityWindow V D_hi.source N_in ell R₂ τ 1 z_a) →
      (2 ≤ i.val → live.observedVelocityWindow Z D_hi.source N_in ell R₃ τ 2 z_a) →
      ∃ fee_z : ℝ,
        multiRate.Pays site.amplitude site.δ τ (i.val + 1) fee_z ∧
        ForcingJet N_out ell D_hi.domain {z_a} (fun x => (fullIntegerVelocityOperators T e x (some a)).1) fee_z ∧
        ForcingJet N_out ell D_hi.domain {z_a} (fun x => (fullIntegerVelocityOperators T e x (some a)).2) fee_z := by
  classical
  intro live N_in D_hi e T ell ret rate_in multiRate hdw hw1 hdetFloor hgainSub hraw hoff hgerm
    z_a hz_a maskFee hMaskJet hMaskPays hU hV hZ
  have hdp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hellLe1 : (ell : ℝ) ≤ 1 := (Real.sqrt_le_sqrt hw1).trans_eq Real.sqrt_one
  obtain ⟨O_U, f_U, hOU, hzU, _, htabU, hpaysU⟩ := hU
  have hVpack : ∃ (O_V : Set X) (f_V : Option (Fin V.weight.count) → ℝ),
      IsOpen O_V ∧ z_a ∈ O_V ∧
      (1 ≤ i.val →
        FullVelocityJetTable (WeightCarrierTable.integer V.weight V.label (live.phase D_hi.source) (live.wavelength D_hi.source))
          e N_in ell O_V {z_a} f_V ∧
        R₂.Pays site.amplitude site.δ τ 1 (∑ l, f_V l)) := by
    by_cases h1 : 1 ≤ i.val
    · obtain ⟨O_V, f_V, hOV, hzV, _, htabV, hpaysV⟩ := hV h1
      exact ⟨O_V, f_V, hOV, hzV, fun _ => ⟨htabV, hpaysV⟩⟩
    · exact ⟨Set.univ, fun _ => 0, isOpen_univ, mem_univ _, fun h => absurd h h1⟩
  have hZpack : ∃ (O_Z : Set X) (f_Z : Option (Fin Z.weight.count) → ℝ),
      IsOpen O_Z ∧ z_a ∈ O_Z ∧
      (2 ≤ i.val →
        FullVelocityJetTable (WeightCarrierTable.integer Z.weight Z.label (live.phase D_hi.source) (live.wavelength D_hi.source))
          e N_in ell O_Z {z_a} f_Z ∧
        R₃.Pays site.amplitude site.δ τ 2 (∑ l, f_Z l)) := by
    by_cases h2 : 2 ≤ i.val
    · obtain ⟨O_Z, f_Z, hOZ, hzZ, _, htabZ, hpaysZ⟩ := hZ h2
      exact ⟨O_Z, f_Z, hOZ, hzZ, fun _ => ⟨htabZ, hpaysZ⟩⟩
    · exact ⟨Set.univ, fun _ => 0, isOpen_univ, mem_univ _, fun h => absurd h h2⟩
  obtain ⟨O_V, f_V, hOV, hzV, hVspec⟩ := hVpack
  obtain ⟨O_Z, f_Z, hOZ, hzZ, hZspec⟩ := hZpack
  let O_all : Set X := D_hi.domain ∩ (O_U ∩ (O_V ∩ O_Z))
  have hOall : IsOpen O_all := hraw.openDomain.inter (hOU.inter (hOV.inter hOZ))
  have hzAll : z_a ∈ O_all := ⟨hraw.sample hz_a, hzU, hzV, hzZ⟩
  have hsubDom : O_all ⊆ D_hi.domain := Set.inter_subset_left
  have hsubU : O_all ⊆ O_U := Set.inter_subset_right.trans Set.inter_subset_left
  have hsubV : O_all ⊆ O_V := Set.inter_subset_right.trans (Set.inter_subset_right.trans Set.inter_subset_left)
  have hsubZ : O_all ⊆ O_Z := Set.inter_subset_right.trans (Set.inter_subset_right.trans Set.inter_subset_right)
  have hsing : ({z_a} : Set X) ⊆ O_all := Set.singleton_subset_iff.mpr hzAll
  have hself := sameChart_seed_transition e O_all (hsubDom.trans hraw.inChart)
  let R_id := (e : M → X) ∘ (e.symm : X → M)
  have him : R_id '' ({z_a} : Set X) = {z_a} := by
    dsimp only [R_id]
    rw [Set.image_singleton, (hself.2.2 z_a hzAll).1]
  let ku := U.carriers (live.phase D_hi.source) (live.wavelength D_hi.source)
  let kv := V.carriers (live.phase D_hi.source) (live.wavelength D_hi.source)
  let kz := Z.carriers (live.phase D_hi.source) (live.wavelength D_hi.source)
  have hfold := quarticFoldedSourceRows_prepaid_seed j ku kv kz e e D_hi.label i mask N_in ell hellLe1
    O_all O_all {z_a} D_hi.outerBody hOall hOall hsing f_U f_V f_Z 1 maskFee
    (hMaskJet.restrict_domain hsubDom) (fun y hy => hoff y (hsubDom hy)) cut R₁ R₂ R₃
    site.positive site.small hdp hτ hMaskPays
    hself.1 hself.2.1 (fun y hy k k1 _ => (hself.2.2 y (hsing hy)).2 k k1)
    (by
      change FullVelocityJetTable _ e N_in ell O_all (R_id '' {z_a}) f_U
      rw [him]
      exact fun l => ⟨(htabU l).1.restrict_domain hsubU, (htabU l).2.restrict_domain hsubU⟩)
    hpaysU
    (fun h1 => ⟨by
      change FullVelocityJetTable _ e N_in ell O_all (R_id '' {z_a}) f_V
      rw [him]
      exact fun l => ⟨((hVspec h1).1 l).1.restrict_domain hsubV, ((hVspec h1).1 l).2.restrict_domain hsubV⟩,
      (hVspec h1).2⟩)
    (fun h2 => ⟨by
      change FullVelocityJetTable _ e N_in ell O_all (R_id '' {z_a}) f_Z
      rw [him]
      exact fun l => ⟨((hZspec h2).1 l).1.restrict_domain hsubZ, ((hZspec h2).1 l).2.restrict_domain hsubZ⟩,
      (hZspec h2).2⟩)
  let Q := quarticSourcePrice ku kv kz N_in f_U f_V f_Z
  let seedZ : ℝ := (2 : ℝ) ^ N_in * maskFee *
    (‖integerFeedbackStressRead j‖ * (forcingTransitionPrice (1 : ℝ) N_in * (Q D_hi.label i + Q (-D_hi.label) i)))
  have hseedNN : 0 ≤ seedZ := hfold.2.nonneg
  have hinputDom : IntegerReturnInput D_hi.domain {z_a} D_hi.outerBody ell N_in seedZ D_hi.forcing :=
    ⟨hraw.input.1, hraw.input.2.1, hraw.input.2.2.1, hfold.1.2.2.2⟩
  have heMax := nativeChart_mem_maximalAtlas (site.atlas.smoothChart D_hi.source) (site.center D_hi.source) site.scale
  have hGsm := contMDiff_const_rescale site.reference site.smooth (site.scale : ℝ)⁻¹
  have hjets := subsetGermReturn_spec_nonneg (κ := Reg) («ι» := «ι») (q := q) (M := M)
    j β basis R N_out depthₛ det D_hi e heMax site.G hGsm site.slope site.amplitude site.δ
    site.slope_le site.positive hdp hdw hw1 hdetFloor hgainSub hraw
    {z_a} (Set.singleton_subset_iff.mpr hz_a) seedZ hseedNN hinputDom W_out.weight T a hphase hgerm
  let fee_z : ℝ := (ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ) * seedZ
  have hslotEq : (⟨ret.2.coefficient, 0⟩ : ForcingSeedRate).value site.amplitude site.δ τ 1 =
      (ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ) := by
    unfold ForcingSeedRate.value
    simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one, Nat.cast_one]
  have hPays : multiRate.Pays site.amplitude site.δ τ (i.val + 1) fee_z := by
    have h1 : (⟨ret.2.coefficient, 0⟩ : ForcingSeedRate).Pays site.amplitude site.δ τ 1
        ((ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ)) :=
      ⟨mul_nonneg ret.2.coefficient.2 (Real.rpow_nonneg hdp.le _), hslotEq.ge⟩
    have hmul := hfold.2.mul site.positive hdp h1
    change multiRate.Pays site.amplitude site.δ τ (i.val + 1)
      (seedZ * ((ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ))) at hmul
    have hcomm : seedZ * ((ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ)) = fee_z := by
      dsimp only [fee_z]; ring
    rw [hcomm] at hmul
    exact hmul
  have h1 := hjets.1.change_width (v := ell) (Nat.le_add_right N_out 2) Subset.rfl Subset.rfl
  have h2 := hjets.2.change_width (v := ell) (Nat.le_add_right N_out 2) Subset.rfl Subset.rfl
  have hdiv : (ell : ℝ) / Real.sqrt (site.amplitude ^ D_hi.exponent) = 1 := div_self ell.property.ne'
  rw [hdiv, max_self, one_pow, one_mul] at h1 h2
  exact ⟨fee_z, hPays, h1, h2⟩

/-- **Attenuated Arbitrary-Order `N_out` Multi-Letter Germ Reader**:
Directly produces `fee_z` paid by `highOrderMultiRate rate_in ret.2.coefficient` BOTH globally
AND with `(keyAttenWeight ... (e.symm z_a)) ^ P_mom / max 1 (2 * max C_U (max C_V C_Z))`
attenuation — with **ZERO `N_out`-growth in `h`-loss**! -/
theorem attenuated_multiLetter_velocity_of_germ_highOrder
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (R : MixedInverseRates) (N_out depthₛ : ℕ) (det : ℝ≥0)
    {U V Z : Weight} {i : Fin 3}
    (W_out : Weight) (a : Fin W_out.weight.count)
    (base : Word) (mask : X → ℝ)
    (cut R₁ R₂ R₃ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (hphase : (WeightCarrierTable.integer W_out.weight W_out.label
      ((site.withMaterialPhases phase wave).phase base.source)
      ((site.withMaterialPhases phase wave).wavelength base.source)).phase a =
      materialIntegerPhase base.label base.phase base.wavelength)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos)
    (key : Reg) (P_mom : ℕ) (hkey : key ∈ base.label.support)
    {C_U C_V C_Z : ℝ} (hCU : 0 ≤ C_U) (hCV : 0 ≤ C_V) (hCZ : 0 ≤ C_Z) :
    let live := site.withMaterialPhases phase wave
    let N_in := N_out + 3 + depthₛ
    let D_hi := base.prepaidMaterialCell j live U V Z i mask N_in cut R₁ R₂ R₃ τ
    let e := site.chart D_hi.source
    let T := WeightCarrierTable.integer W_out.weight W_out.label (live.phase D_hi.source) (live.wavelength D_hi.source)
    let ell : Pos := ⟨Real.sqrt (site.amplitude ^ D_hi.exponent),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let ret := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis R N_out depthₛ det
    let rate_in := foldedPhysicalSeedRate j N_in 1 cut R₁ R₂ R₃ i
    let multiRate := highOrderMultiRate rate_in ret.2.coefficient
    let C_high := max 1 (2 * max C_U (max C_V C_Z))
    site.δ ≤ site.amplitude ^ D_hi.exponent →
    site.amplitude ^ D_hi.exponent ≤ 1 →
    site.δ ^ (1 / 2 : ℝ) ≤ (det : ℝ) * D_hi.determinant →
    ret.1 * (site.amplitude ^ D_hi.exponent / (Real.sqrt (site.amplitude ^ D_hi.exponent) * D_hi.determinant)) ≤ 1 →
    R.words j β basis D_hi e site.G site.slope site.amplitude N_in →
    (∀ y ∈ D_hi.domain, y ∉ D_hi.outerBody → mask y = 0) →
    (∀ y ∈ D_hi.domain, ∀ c : Fin (criticalDim n),
      let geo := D_hi.geometry j e site.G site.slope site.amplitude
      let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D_hi.forcing d.val).1
      let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D_hi.forcing d.val).2
      (fun x => (W_out.weight.realField a (e.symm x) c : ℂ) +
        Complex.I * (W_out.weight.imagField a (e.symm x) c : ℂ)) =ᶠ[𝓝 y]
        fun x => T.phase a x * integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x) →
    ∀ z_a : X, z_a ∈ D_hi.samples →
    ∀ (maskFee : ℝ),
      ForcingJet N_in ell D_hi.domain {z_a} mask maskFee →
      cut.Pays site.amplitude site.δ τ 0 maskFee →
      LetterAttenuatedVelocityWindow live U D_hi.source N_in P_mom ell R₁ τ 0
        keyOwner keyCenter keyScale key C_U z_a →
      (1 ≤ i.val → LetterAttenuatedVelocityWindow live V D_hi.source N_in P_mom ell R₂ τ 1
        keyOwner keyCenter keyScale key C_V z_a) →
      (2 ≤ i.val → LetterAttenuatedVelocityWindow live Z D_hi.source N_in P_mom ell R₃ τ 2
        keyOwner keyCenter keyScale key C_Z z_a) →
      ∃ fee_z : ℝ,
        multiRate.Pays site.amplitude site.δ τ (i.val + 1) fee_z ∧
        multiRate.Pays site.amplitude site.δ τ (i.val + 1)
          (((keyAttenWeight site keyOwner keyCenter keyScale key (e.symm z_a)) ^ P_mom / C_high) * fee_z) ∧
        ForcingJet N_out ell D_hi.domain {z_a} (fun x => (fullIntegerVelocityOperators T e x (some a)).1) fee_z ∧
        ForcingJet N_out ell D_hi.domain {z_a} (fun x => (fullIntegerVelocityOperators T e x (some a)).2) fee_z := by
  classical
  intro live N_in D_hi e T ell ret rate_in multiRate C_high hdw hw1 hdetFloor hgainSub hraw hoff hgerm
    z_a hz_a maskFee hMaskJet hMaskPays hU hV hZ
  have hdp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hellLe1 : (ell : ℝ) ≤ 1 := (Real.sqrt_le_sqrt hw1).trans_eq Real.sqrt_one
  let w_att : ℝ := (keyAttenWeight site keyOwner keyCenter keyScale key (e.symm z_a)) ^ P_mom
  have hwNN : 0 ≤ w_att := pow_nonneg (keyAttenWeight_pos site keyOwner keyCenter keyScale key _).le P_mom
  have hChigh1 : 1 ≤ C_high := le_max_left _ _
  have hChighPos : 0 < C_high := zero_lt_one.trans_le hChigh1
  obtain ⟨O_U, f_U, hOU, hzU, _, htabU, hpaysU, hattU⟩ := hU
  have hVpack : ∃ (O_V : Set X) (f_V : Option (Fin V.weight.count) → ℝ),
      IsOpen O_V ∧ z_a ∈ O_V ∧
      (1 ≤ i.val →
        FullVelocityJetTable (WeightCarrierTable.integer V.weight V.label (live.phase D_hi.source) (live.wavelength D_hi.source))
          e N_in ell O_V {z_a} f_V ∧
        R₂.Pays site.amplitude site.δ τ 1 (∑ l, f_V l) ∧
        w_att * (∑ l ∈ Finset.univ.filter (fun l => key ∈ (V.label l).support), f_V (some l)) ≤
          C_V * R₂.value site.amplitude site.δ τ 1) := by
    by_cases h1 : 1 ≤ i.val
    · obtain ⟨O_V, f_V, hOV, hzV, _, htabV, hpaysV, hattV⟩ := hV h1
      exact ⟨O_V, f_V, hOV, hzV, fun _ => ⟨htabV, hpaysV, hattV⟩⟩
    · exact ⟨Set.univ, fun _ => 0, isOpen_univ, mem_univ _, fun h => absurd h h1⟩
  have hZpack : ∃ (O_Z : Set X) (f_Z : Option (Fin Z.weight.count) → ℝ),
      IsOpen O_Z ∧ z_a ∈ O_Z ∧
      (2 ≤ i.val →
        FullVelocityJetTable (WeightCarrierTable.integer Z.weight Z.label (live.phase D_hi.source) (live.wavelength D_hi.source))
          e N_in ell O_Z {z_a} f_Z ∧
        R₃.Pays site.amplitude site.δ τ 2 (∑ l, f_Z l) ∧
        w_att * (∑ l ∈ Finset.univ.filter (fun l => key ∈ (Z.label l).support), f_Z (some l)) ≤
          C_Z * R₃.value site.amplitude site.δ τ 2) := by
    by_cases h2 : 2 ≤ i.val
    · obtain ⟨O_Z, f_Z, hOZ, hzZ, _, htabZ, hpaysZ, hattZ⟩ := hZ h2
      exact ⟨O_Z, f_Z, hOZ, hzZ, fun _ => ⟨htabZ, hpaysZ, hattZ⟩⟩
    · exact ⟨Set.univ, fun _ => 0, isOpen_univ, mem_univ _, fun h => absurd h h2⟩
  obtain ⟨O_V, f_V, hOV, hzV, hVspec⟩ := hVpack
  obtain ⟨O_Z, f_Z, hOZ, hzZ, hZspec⟩ := hZpack
  let O_all : Set X := D_hi.domain ∩ (O_U ∩ (O_V ∩ O_Z))
  have hOall : IsOpen O_all := hraw.openDomain.inter (hOU.inter (hOV.inter hOZ))
  have hzAll : z_a ∈ O_all := ⟨hraw.sample hz_a, hzU, hzV, hzZ⟩
  have hsubDom : O_all ⊆ D_hi.domain := Set.inter_subset_left
  have hsubU : O_all ⊆ O_U := Set.inter_subset_right.trans Set.inter_subset_left
  have hsubV : O_all ⊆ O_V := Set.inter_subset_right.trans (Set.inter_subset_right.trans Set.inter_subset_left)
  have hsubZ : O_all ⊆ O_Z := Set.inter_subset_right.trans (Set.inter_subset_right.trans Set.inter_subset_right)
  have hsing : ({z_a} : Set X) ⊆ O_all := Set.singleton_subset_iff.mpr hzAll
  have hself := sameChart_seed_transition e O_all (hsubDom.trans hraw.inChart)
  let R_id := (e : M → X) ∘ (e.symm : X → M)
  have him : R_id '' ({z_a} : Set X) = {z_a} := by
    dsimp only [R_id]
    rw [Set.image_singleton, (hself.2.2 z_a hzAll).1]
  let ku := U.carriers (live.phase D_hi.source) (live.wavelength D_hi.source)
  let kv := V.carriers (live.phase D_hi.source) (live.wavelength D_hi.source)
  let kz := Z.carriers (live.phase D_hi.source) (live.wavelength D_hi.source)
  have hfold := quarticFoldedSourceRows_attenuated_seed j ku kv kz e e hkey i mask N_in ell hellLe1
    O_all O_all {z_a} D_hi.outerBody hOall hOall hsing f_U f_V f_Z 1 maskFee
    (hMaskJet.restrict_domain hsubDom) (fun y hy => hoff y (hsubDom hy)) cut R₁ R₂ R₃
    site.positive site.small hdp hτ hwNN hCU hCV hCZ hMaskPays
    hself.1 hself.2.1 (fun y hy k k1 _ => (hself.2.2 y (hsing hy)).2 k k1)
    (by
      change FullVelocityJetTable _ e N_in ell O_all (R_id '' {z_a}) f_U
      rw [him]
      exact fun l => ⟨(htabU l).1.restrict_domain hsubU, (htabU l).2.restrict_domain hsubU⟩)
    hpaysU
    (by rw [sum_filter_option_slotLabel_eq]; exact hattU)
    (fun h1 => ⟨by
      change FullVelocityJetTable _ e N_in ell O_all (R_id '' {z_a}) f_V
      rw [him]
      exact fun l => ⟨((hVspec h1).1 l).1.restrict_domain hsubV, ((hVspec h1).1 l).2.restrict_domain hsubV⟩,
      (hVspec h1).2.1,
      by rw [sum_filter_option_slotLabel_eq]; exact (hVspec h1).2.2⟩)
    (fun h2 => ⟨by
      change FullVelocityJetTable _ e N_in ell O_all (R_id '' {z_a}) f_Z
      rw [him]
      exact fun l => ⟨((hZspec h2).1 l).1.restrict_domain hsubZ, ((hZspec h2).1 l).2.restrict_domain hsubZ⟩,
      (hZspec h2).2.1,
      by rw [sum_filter_option_slotLabel_eq]; exact (hZspec h2).2.2⟩)
  let Q := quarticSourcePrice ku kv kz N_in f_U f_V f_Z
  let seedZ : ℝ := (2 : ℝ) ^ N_in * maskFee *
    (‖integerFeedbackStressRead j‖ * (forcingTransitionPrice (1 : ℝ) N_in * (Q D_hi.label i + Q (-D_hi.label) i)))
  have hseedNN : 0 ≤ seedZ := hfold.2.1.nonneg
  have hinputDom : IntegerReturnInput D_hi.domain {z_a} D_hi.outerBody ell N_in seedZ D_hi.forcing :=
    ⟨hraw.input.1, hraw.input.2.1, hraw.input.2.2.1, hfold.1.2.2.2⟩
  have heMax := nativeChart_mem_maximalAtlas (site.atlas.smoothChart D_hi.source) (site.center D_hi.source) site.scale
  have hGsm := contMDiff_const_rescale site.reference site.smooth (site.scale : ℝ)⁻¹
  have hjets := subsetGermReturn_spec_nonneg (κ := Reg) («ι» := «ι») (q := q) (M := M)
    j β basis R N_out depthₛ det D_hi e heMax site.G hGsm site.slope site.amplitude site.δ
    site.slope_le site.positive hdp hdw hw1 hdetFloor hgainSub hraw
    {z_a} (Set.singleton_subset_iff.mpr hz_a) seedZ hseedNN hinputDom W_out.weight T a hphase hgerm
  let fee_z : ℝ := (ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ) * seedZ
  have hslotEq : (⟨ret.2.coefficient, 0⟩ : ForcingSeedRate).value site.amplitude site.δ τ 1 =
      (ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ) := by
    unfold ForcingSeedRate.value
    simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one, Nat.cast_one]
  have hslotPays : (⟨ret.2.coefficient, 0⟩ : ForcingSeedRate).Pays site.amplitude site.δ τ 1
      ((ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ)) :=
    ⟨mul_nonneg ret.2.coefficient.2 (Real.rpow_nonneg hdp.le _), hslotEq.ge⟩
  have hPays : multiRate.Pays site.amplitude site.δ τ (i.val + 1) fee_z := by
    have hmul := hfold.2.1.mul site.positive hdp hslotPays
    change multiRate.Pays site.amplitude site.δ τ (i.val + 1)
      (seedZ * ((ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ))) at hmul
    have hcomm : seedZ * ((ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ)) = fee_z := by
      dsimp only [fee_z]; ring
    rw [hcomm] at hmul
    exact hmul
  have hPaysAtt : multiRate.Pays site.amplitude site.δ τ (i.val + 1) ((w_att / C_high) * fee_z) := by
    have hseedAtt : rate_in.Pays site.amplitude site.δ τ i.val ((w_att / C_high) * seedZ) := by
      refine ⟨mul_nonneg (div_nonneg hwNN hChighPos.le) hseedNN, ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ hChighPos]
      calc
        w_att * seedZ ≤ (2 * max C_U (max C_V C_Z)) * rate_in.value site.amplitude site.δ τ i.val := hfold.2.2
        _ ≤ C_high * rate_in.value site.amplitude site.δ τ i.val :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (rate_in.value_nonneg site.positive.le hdp.le τ i.val)
        _ = rate_in.value site.amplitude site.δ τ i.val * C_high := mul_comm _ _
    have hmul := hseedAtt.mul site.positive hdp hslotPays
    have hcomm : (w_att / C_high) * seedZ * ((ret.2.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ)) =
        (w_att / C_high) * fee_z := by
      dsimp only [fee_z]; ring
    rw [hcomm] at hmul
    exact hmul
  have h1 := hjets.1.change_width (v := ell) (Nat.le_add_right N_out 2) Subset.rfl Subset.rfl
  have h2 := hjets.2.change_width (v := ell) (Nat.le_add_right N_out 2) Subset.rfl Subset.rfl
  have hdiv : (ell : ℝ) / Real.sqrt (site.amplitude ^ D_hi.exponent) = 1 := div_self ell.property.ne'
  rw [hdiv, max_self, one_pow, one_mul] at h1 h2
  exact ⟨fee_z, hPays, hPaysAtt, h1, h2⟩

private lemma band0_highOrder_home_attenuated_clean
    {n J₂ i : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {domain sample : Set (E n)} {re im : E n → V}
    {u : Pos} {h δ d₀Sq τ f w : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (hd₀Sq : 0 < d₀Sq) (hδLe : δ ≤ d₀Sq)
    (width : d₀Sq ≤ 2 * (u : ℝ) ^ 2) (hw : 1 ≤ w)
    (source : ForcingSeedRate) (fixed growth : ℝ≥0)
    (a : ForcingJet J₂ u domain sample re (f / w))
    (b : ForcingJet J₂ u domain sample im (f / w))
    (hfNN : 0 ≤ f)
    (bound : (u : ℝ) ^ 3 * f ≤ source.value h δ τ i * h ^ (-(growth : ℝ) * τ) * (fixed : ℝ)) :
    let d₀ : Pos := ⟨Real.sqrt d₀Sq, Real.sqrt_pos.mpr hd₀Sq⟩
    ∃ fee_z : ℝ, 0 ≤ fee_z ∧
      ForcingJet J₂ d₀ domain sample re fee_z ∧
      ForcingJet J₂ d₀ domain sample im fee_z ∧
      (band0HighOrderSingleRate source J₂ fixed growth).Pays h δ τ (i + 1) (w * fee_z) ∧
      (band0HighOrderSingleRate source J₂ fixed growth).Pays h δ τ (i + 1) fee_z := by
  intro d₀
  have hwPos : 0 < w := zero_lt_one.trans_le hw
  have half : (d₀ : ℝ) ≤ 2 * (u : ℝ) := by
    change Real.sqrt d₀Sq ≤ 2 * (u : ℝ)
    nlinarith [Real.sq_sqrt hd₀Sq.le, u.property]
  have ratio : max 1 ((d₀ : ℝ) / (u : ℝ)) ≤ 2 :=
    max_le (by norm_num) ((div_le_iff₀ u.property).mpr half)
  have ratio0 : 0 ≤ max 1 ((d₀ : ℝ) / (u : ℝ)) := zero_le_one.trans (le_max_left _ _)
  have cube : (Real.sqrt d₀Sq) ^ 3 ≤ 8 * (u : ℝ) ^ 3 :=
    (pow_le_pow_left₀ d₀.property.le half 3).trans_eq (by ring)
  have hCubeU : (Real.sqrt δ) ^ 3 ≤ 8 * (u : ℝ) ^ 3 :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg δ) (Real.sqrt_le_sqrt hδLe) 3).trans cube
  let seed := source.value h δ τ i
  have charge : f ≤ 8 * (seed * h ^ (-(growth : ℝ) * τ) * (fixed : ℝ)) * ((Real.sqrt δ) ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr dp) 3)]
    exact (mul_le_mul_of_nonneg_left hCubeU hfNN).trans (by unfold seed; nlinarith only [bound])
  let fee_z : ℝ := (max 1 ((d₀ : ℝ) / (u : ℝ))) ^ J₂ * (f / w)
  have hfeeNN : 0 ≤ fee_z := mul_nonneg (pow_nonneg ratio0 _) (div_nonneg hfNN hwPos.le)
  have hmulEq : w * fee_z = (max 1 ((d₀ : ℝ) / (u : ℝ))) ^ J₂ * f := by
    dsimp only [fee_z]; field_simp [hwPos.ne']
  have paid : source.Pays h δ τ i seed := ⟨source.value_nonneg hp.le dp.le _ _, le_rfl⟩
  have hPaysW : (band0HighOrderSingleRate source J₂ fixed growth).Pays h δ τ (i + 1) (w * fee_z) := by
    rw [hmulEq]
    unfold band0HighOrderSingleRate
    apply paid.mul_slot hp dp (mul_nonneg (pow_nonneg ratio0 _) hfNN)
    have scale : (max 1 ((d₀ : ℝ) / (u : ℝ))) ^ J₂ ≤ (2 : ℝ) ^ J₂ := pow_le_pow_left₀ ratio0 ratio J₂
    apply (mul_le_mul scale charge hfNN (by positivity)).trans_eq
    simp only [ForcingSeedRate.value, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, Nat.cast_one, mul_one]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast dp.le, ← Real.rpow_neg dp.le]
    norm_num; ring
  have hPaysZ : (band0HighOrderSingleRate source J₂ fixed growth).Pays h δ τ (i + 1) fee_z :=
    hPaysW.down hfeeNN (le_mul_of_one_le_left hfeeNN hw)
  exact ⟨fee_z, hfeeNN,
    a.change_width (v := d₀) le_rfl Subset.rfl Subset.rfl,
    b.change_width (v := d₀) le_rfl Subset.rfl Subset.rfl,
    hPaysW, hPaysZ⟩

/-- **Arbitrary-Order `N_out` Band-0 Attenuated Return Window (`A₀` for Stage 0 `Y_w` and `A₁` for Stage 1 `Z_w`)**:
Propagates `LetterAttenuatedVelocityWindow` at **ANY** output order `N_out : ℕ` (e.g., `L₂_stage1`,
`L₂_stage2`, `J₂_fourth`) on Band-0 coarse width `d₀ = √(h ^ blockExponent r)`, returning
`outRate := meanRate.plus (enlargedBand0HighOrderModeRate ... R_harm N_out fixed growth mixedRate)`
whose `.loss ≤ (bookₛ.2 t.succ).loss` (**100% independent of `N_out`**)! -/
theorem stage_band0_highOrder_attenuated_return_window
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    {U V Z : Weight} {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (hmeshLe1 : (mesh : ℝ) ≤ 1)
    (hfitsCoarse : Real.sqrt (site.amplitude ^ blockExponent r) ≤ (mesh : ℝ))
    (hbody : ∀ c, A.spectrum.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (A.spectrum.origin c) (idx c))
    (hmask : ∀ c, (A.spectrum.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (A.spectrum.origin c) (idx c))
    (N_out : ℕ)
    (R_U R_V : ForcingSeedRate)
    (actual :
      let live := site.withMaterialPhases phase wave
      let depthₛ := nativeGridFeedbackDepth n r
      let N_in := N_out + 3 + depthₛ
      let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
      let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
      let tauₛ := parsₛ.β + parsₛ.η
      let cut_in := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N_in)
      ((∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → Word,
        ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
          let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
          let mask := fun y : X => A.spectrum.partition (mixedGridCell A.spectrum.labels a)
            ((site.chart base.source).symm y)
          ((ratesₛ t.castSucc).words j β basis ({base.blank with seed := 1} : Word)
              (site.chart base.source) site.G site.slope site.amplitude N_in ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = blockExponent r ∧
            site.amplitude ^ parsₛ.detLoss ≤ (pricesₛ.det t.castSucc : ℝ) * base.determinant ∧
            base.samples = A.spectrum.body (mixedGridCell A.spectrum.labels a)) ∧
          let D_hi := base.prepaidMaterialCell j live U V Z t.castSucc mask N_in cut_in R_U R_V (ForcingSeedRate.fixed 0) tauₛ
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D_hi.source).symm '' D_hi.body ∧
          (∀ y ∈ D_hi.domain, ∀ c : Fin (criticalDim n),
            let geo := D_hi.geometry j (site.chart D_hi.source) site.G site.slope site.amplitude
            let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D_hi.forcing d.val).1
            let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D_hi.forcing d.val).2
            (fun x => ((A.modes a).realField ((site.chart D_hi.source).symm x) c : ℂ) +
              Complex.I * ((A.modes a).imagField ((site.chart D_hi.source).symm x) c : ℂ)) =ᶠ[𝓝 y]
              fun x => materialIntegerPhase D_hi.label D_hi.phase D_hi.wavelength x *
                integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x)))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave A.spectrum cover)
    (overlap : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (charged : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) *
      ((pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β +
       (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).η))
    (unique : Injective (fun c => (A.spectrum.origin c, idx c)))
    (sourceBody : ∀ c, A.spectrum.body c =
      site.chart (A.spectrum.origin c) '' tsupport (A.spectrum.partition c))
    (width : site.exponent = blockExponent r +
      2 * (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)
    (R_harm fixed growth : ℝ≥0)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos) (P_mom : ℕ)
    (one : EnlargedBand0AttenuatedHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates cost A
      origin mesh idx R_harm keyOwner keyCenter keyScale P_mom N_out fixed growth)
    {C_U C_V : ℝ} (hCU : 0 ≤ C_U) (hCV : 0 ≤ C_V)
    (meanRate : ForcingSeedRate) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let N_in := N_out + 3 + depthₛ
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    let tauₛ := parsₛ.β + parsₛ.η
    let cut_in := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N_in)
    let ret := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ t.castSucc) N_out depthₛ (pricesₛ.det t.castSucc)
    let rate_in := foldedPhysicalSeedRate j N_in 1 cut_in R_U R_V (ForcingSeedRate.fixed 0) t.castSucc
    let mixedRate := highOrderMultiRate rate_in ret.2.coefficient
    let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let modeRate := enlargedBand0HighOrderModeRate (q := q) (t := t) j β basis site r m₀ rawRates cost
      R_harm N_out fixed growth mixedRate
    let outRate := meanRate.plus modeRate
    let C_high := max 1 (2 * max C_U (max C_V 0))
    ret.1 * ((pricesₛ.det t.castSucc : ℝ) * site.amplitude ^ (physicalFeedbackGain r)) ≤ 1 →
    (∀ b z, z ∈ site.obs b → ∃ meanFee : ℝ,
      meanRate.Pays site.amplitude site.δ tauₛ (t.val + 1) meanFee ∧
      ∀ l ≤ N_out, (d₀ : ℝ) ^ l *
        ‖iteratedFDeriv ℝ (l + 1) (A.output.weight.mean ∘ ((site.chart b).symm : X → M)) z‖ ≤ meanFee) →
    (∀ key : Reg, ∀ o z, z ∈ site.obs o →
      LetterAttenuatedVelocityWindow live U o N_in P_mom d₀ R_U tauₛ 0
        keyOwner keyCenter keyScale key C_U z) →
    (1 ≤ t.val → ∀ key : Reg, ∀ o z, z ∈ site.obs o →
      LetterAttenuatedVelocityWindow live V o N_in P_mom d₀ R_V tauₛ 1
        keyOwner keyCenter keyScale key C_V z) →
    ∀ key : Reg, ∀ b z, z ∈ site.obs b →
      LetterAttenuatedVelocityWindow live A.output b N_out P_mom d₀ outRate tauₛ (t.val + 1)
        keyOwner keyCenter keyScale key C_high z := by
  classical
  intro live depthₛ N_in ratesₛ windowsₛ pricesₛ parsₛ tauₛ cut_in ret rate_in mixedRate d₀
    modeRate outRate C_high hgainSubCap hMean hUatt hVatt key b z hz
  let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
  let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
  let p := (site.chart b).symm z
  let w_att : ℝ := (keyAttenWeight site keyOwner keyCenter keyScale key p) ^ P_mom
  have hw1 : 1 ≤ w_att := one_le_pow₀ (one_le_keyAttenWeight site keyOwner keyCenter keyScale key p)
  have hwPos : 0 < w_att := zero_lt_one.trans_le hw1
  have hC1 : 1 ≤ C_high := le_max_left _ _
  have hCPos : 0 < C_high := zero_lt_one.trans_le hC1
  have hd₀SqPos : 0 < site.amplitude ^ blockExponent r := Real.rpow_pos_of_pos site.positive _
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have htauNN : 0 ≤ tauₛ := add_nonneg parsₛ.beta_pos.le parsₛ.eta_pos.le
  have hδLe : site.δ ≤ site.amplitude ^ blockExponent r := by
    change site.amplitude ^ site.exponent ≤ site.amplitude ^ blockExponent r
    rw [width]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) parsₛ.beta_pos.le))
  have hd₀Le1 : (d₀ : ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos r).le)).trans_eq
      Real.sqrt_one
  let rad := (R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-parsₛ.β)
  let cells := Finset.univ.filter (fun c : Cut =>
    (tsupport (A.spectrum.partition c)).Nonempty ∧
    site.chart (A.spectrum.origin c) p ∈ closedBall
      (nativeGridCenter (origin (A.spectrum.origin c)) mesh (idx c)) rad)
  have bill := enlarged_history_fine_return_cells (t := t) site phase wave cover rooms
    parsₛ.β tauₛ parsₛ.beta_pos.le (le_add_of_nonneg_right parsₛ.eta_pos.le) R_harm
    pricesₛ.primaryCount charged loss origin mesh idx unique p
  let cellCount := enlargedHistoryCellRate «ι» n R_harm pricesₛ.primaryCount
  let single := band0HighOrderSingleRate sourceₛ N_out fixed growth
  let combined := (cellCount.times single).plus
    (mixedActiveSeedRate (t.val + 2) pricesₛ.primaryCount (ForcingSeedRate.fixed (nativeGridCountRate «ι» n)) mixedRate)
  have per (a : Fin A.spectrum.count) :
      ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
        let e := site.chart o
        let T := WeightCarrierTable.integer A.output.weight A.output.label (live.phase o) (live.wavelength o)
        ((IsOpen domain ∧ body ⊆ sample ∧ sample ⊆ domain ∧
          domain ⊆ e.target ∧ e.symm '' body ⊆ site.window o) ∧
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body) ∧
        (p ∈ e.symm '' body →
          ForcingJet N_out d₀ domain {e p} (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
          ForcingJet N_out d₀ domain {e p} (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f) ∧
        ((mixedGridLabel A.spectrum.labels a).support.card ≤ 1 → p ∈ e.symm '' body →
          mixedGridCell A.spectrum.labels a ∈ cells ∧
          single.Pays site.amplitude site.δ tauₛ (t.val + 1) f ∧
          (key ∈ (A.output.label a).support →
            single.Pays site.amplitude site.δ tauₛ (t.val + 1) ((w_att / C_high) * f))) ∧
        (2 ≤ (mixedGridLabel A.spectrum.labels a).support.card → p ∈ e.symm '' body →
          p ∈ tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a)) ∧
          mixedRate.Pays site.amplitude site.δ tauₛ (t.val + 1) f ∧
          (key ∈ (A.output.label a).support →
            mixedRate.Pays site.amplitude site.δ tauₛ (t.val + 1) ((w_att / C_high) * f))) := by
    by_cases hs : (mixedGridLabel A.spectrum.labels a).support.card ≤ 1
    · let c := mixedGridCell A.spectrum.labels a
      have active : (tsupport (A.spectrum.partition c)).Nonempty := by
        have selected : mixedGridLabel A.spectrum.labels a ∈ A.spectrum.labels c :=
          (mixedGridIndex A.spectrum.labels a).2.property
        unfold RegisteredGridSpectrum.labels at selected
        obtain ⟨_, _, _, w, hw, _⟩ := selectedReturnWordSet_spec selected
        rw [sourceBody] at hw
        obtain ⟨x, hx, _⟩ := hw
        exact ⟨x, hx⟩
      obtain ⟨owner, D₀, B₀, u, f, op, inside, target, window, ball, carried, span, re, im, hattSingle, amount⟩ :=
        one a hs
      let e := site.chart owner
      let held := tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField
      let body := B₀ ∩ e.symm ⁻¹' held
      have supported : held ⊆ e.symm '' body := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := carried hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      have hgeom : (IsOpen D₀ ∧ body ⊆ B₀ ∧ B₀ ⊆ D₀ ∧ D₀ ⊆ e.target ∧ e.symm '' body ⊆ site.window owner) ∧
          held ⊆ e.symm '' body :=
        ⟨⟨op, inter_subset_left, inside, target, (Set.image_mono inter_subset_left).trans window⟩, supported⟩
      by_cases hhit : p ∈ e.symm '' body ∧ key ∈ (A.output.label a).support
      · obtain ⟨⟨x_p, hx_p, hx_eq⟩, hkeyIn⟩ := hhit
        have hxTarget : x_p ∈ e.target := target (inside hx_p.1)
        have hepEq : e p = x_p := by rw [← hx_eq]; exact e.right_inv hxTarget
        have hesymmEq : e.symm (e p) = p := by rw [hepEq, hx_eq]
        have hsingJet := hattSingle key hkeyIn (e p) (by rw [hepEq]; exact hx_p.1)
        rw [hesymmEq] at hsingJet
        obtain ⟨fee_z, hfeeNN, hreZ, himZ, hPaysW, hPaysZ⟩ :=
          band0_highOrder_home_attenuated_clean site.positive hδPos hd₀SqPos hδLe span hw1
            sourceₛ fixed growth hsingJet.1 hsingJet.2 re.budget.2.1 amount
        have hPaysScaled : single.Pays site.amplitude site.δ tauₛ (t.val + 1) ((w_att / C_high) * fee_z) := by
          refine hPaysW.down (mul_nonneg (div_nonneg hwPos.le hCPos.le) hfeeNN) ?_
          rw [div_mul_eq_mul_div]
          exact div_le_self (mul_nonneg hwPos.le hfeeNN) hC1
        refine ⟨owner, D₀, B₀, body, fee_z, hgeom, fun _ => ⟨hreZ, himZ⟩, ?_,
          fun h => False.elim (Nat.not_succ_le_self 1 (h.trans hs))⟩
        intro _ touched
        obtain ⟨x, hx, eq⟩ := touched
        have present : p ∈ held := by rw [← eq]; exact hx.2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, active, ball p present⟩, hPaysZ, fun _ => hPaysScaled⟩
      · obtain ⟨pay, first, second, spent⟩ :=
          band0_highOrder_home site.positive hδPos hd₀SqPos hδLe span sourceₛ fixed growth re im amount
        refine ⟨owner, D₀, B₀, body, pay, hgeom, ?_, ?_,
          fun h => False.elim (Nat.not_succ_le_self 1 (h.trans hs))⟩
        · intro touched
          obtain ⟨x_p, hx_p, hx_eq⟩ := touched
          have hepIn : e p ∈ B₀ := by
            rw [← hx_eq, e.right_inv (target (inside hx_p.1))]; exact hx_p.1
          have h1 := first.change_width (v := d₀) le_rfl Subset.rfl (Set.singleton_subset_iff.mpr hepIn)
          have h2 := second.change_width (v := d₀) le_rfl Subset.rfl (Set.singleton_subset_iff.mpr hepIn)
          rw [div_self d₀.property.ne', max_self, one_pow, one_mul] at h1 h2
          exact ⟨h1, h2⟩
        · intro _ touched
          have ⟨x, hx, eq⟩ := touched
          have present : p ∈ held := by rw [← eq]; exact hx.2
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, active, ball p present⟩, spent,
            fun hkeyIn => False.elim (hhit ⟨touched, hkeyIn⟩)⟩
    · have ha : 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card := Nat.lt_of_not_ge hs
      rcases actual with pure | ⟨geometry, rows⟩
      · exact False.elim (Nat.not_succ_le_self 1 (ha.trans (pure a)))
      let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
      let c := mixedGridCell A.spectrum.labels a
      let e := site.chart base.source
      let mask := fun y : X => A.spectrum.partition c (e.symm y)
      let D_hi := base.prepaidMaterialCell j live U V Z t.castSucc mask N_in cut_in R_U R_V (ForcingSeedRate.fixed 0) tauₛ
      obtain ⟨⟨hblank, houter, hinside, hexp, hfloor, hsamples⟩, hcarried, hgerm⟩ := rows a ha
      have killed (y : X) (dead : mask y = 0) : D_hi.forcing.1 y = 0 ∧ D_hi.forcing.2 y = 0 := by
        simp only [D_hi, MixedIntegerWord.prepaidMaterialCell, MixedIntegerWord.withFoldedSource,
          quarticFoldedSourceRows, dead, zero_smul, and_self]
      have placed : D_hi.body ⊆ D_hi.outerBody := by
        apply mixedWordBody_subset D_hi.forcing hblank.compact.isClosed
        intro y hy outside
        exact killed y (notMem_tsupport_iff_eventuallyEq.mp (fun h => outside (houter ⟨hy, h⟩))).eq_of_nhds
      have hbodySample : D_hi.body ⊆ D_hi.samples := placed.trans hblank.sampledBody
      have htarget : D_hi.body ⊆ e.target := hbodySample.trans (hblank.sample.trans hblank.inChart)
      have hgeom : (IsOpen D_hi.domain ∧ D_hi.body ⊆ D_hi.samples ∧ D_hi.samples ⊆ D_hi.domain ∧
          D_hi.domain ⊆ e.target ∧ e.symm '' D_hi.body ⊆ site.window D_hi.source) ∧
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' D_hi.body :=
        ⟨⟨hblank.openDomain, hbodySample, hblank.sample, hblank.inChart,
          (Set.image_mono placed).trans hinside⟩, hcarried⟩
      have hmaskSupp : e.symm '' D_hi.body ⊆ tsupport (A.spectrum.partition c) :=
        mixedWordBody_subset_material_support e D_hi (A.spectrum.partition c) htarget
          (fun y _ zero => killed y zero)
      by_cases hocc : p ∈ e.symm '' D_hi.body
      · obtain ⟨z_a, hz_body, hz_eq⟩ := hocc
        have hz_samp : z_a ∈ D_hi.samples := hbodySample hz_body
        have hz_dom : z_a ∈ D_hi.domain := hblank.sample hz_samp
        have hz_targ : z_a ∈ e.target := hblank.inChart hz_dom
        have hepEq : e p = z_a := by rw [← hz_eq]; exact e.right_inv hz_targ
        have hband := prepaid_nativeGrid_band parsₛ site.positive site.small
          (pricesₛ.determinant t.castSucc).property hfloor (Or.inl hexp)
        have hdelta : site.δ = site.amplitude ^ (blockExponent r + 2 * parsₛ.β) :=
          congrArg (fun x : ℝ => site.amplitude ^ x) width
        have hdw : site.δ ≤ site.amplitude ^ D_hi.exponent := hdelta.trans_le hband.1
        have hdetFloor : site.δ ^ (1 / 2 : ℝ) ≤ (pricesₛ.det t.castSucc : ℝ) * D_hi.determinant := by
          rw [hdelta]; exact hband.2.2.2.1
        have hgainSub : ret.1 * (site.amplitude ^ D_hi.exponent /
            (Real.sqrt (site.amplitude ^ D_hi.exponent) * D_hi.determinant)) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hband.2.2.2.2
            (zero_le_one.trans (subsetGermReturn_bounds (κ := Reg) («ι» := «ι») (q := q) (M := M)
              j β basis (ratesₛ t.castSucc) N_out depthₛ (pricesₛ.det t.castSucc)).1)).trans hgainSubCap
        have hpts : ∀ z' ∈ base.samples ∩ tsupport mask,
            Nonempty (MixedCellPointTables base live U V Z t.castSucc N_in mask
              cut_in R_U R_V (ForcingSeedRate.fixed 0) tauₛ z') := by
          intro z' hz'
          have hsrc' : z' ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh
              (A.spectrum.origin c) (idx c) := by
            rw [← hbody c, ← hsamples]; exact hz'.1
          have hseen' := (physicalGridSourceBody_spec site.atlas site.center site.scale origin mesh
            (A.spectrum.origin c) (idx c) site.smallScale).2.1 hsrc'
          have hnative : mask = physicalGridMask site.atlas site.center site.scale origin mesh
              (A.spectrum.origin c) (idx c) ∘ (e.symm : X → M) := by
            funext y; exact congrFun (hmask c) (e.symm y)
          have hfit' : Real.sqrt (site.amplitude ^ base.exponent) ≤ (mesh : ℝ) := by
            rw [hexp]; exact hfitsCoarse
          have hd₀Eq : (⟨Real.sqrt (site.amplitude ^ base.exponent),
              Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = d₀ :=
            Subtype.ext (show Real.sqrt (site.amplitude ^ base.exponent) = Real.sqrt (site.amplitude ^ blockExponent r) by
              rw [hexp])
          rw [hnative]
          exact base.observedGridPointTable live origin mesh (idx c) N_in hmeshLe1 hfit'
            hblank.openDomain hblank.inChart z' (hblank.sample hz'.1) hsrc' U V Z t.castSucc
            R_U R_V (ForcingSeedRate.fixed 0) tauₛ
            (by
              change live.observedVelocityWindow U base.source N_in
                ⟨Real.sqrt (site.amplitude ^ base.exponent), _⟩ R_U tauₛ 0 z'
              rw [hd₀Eq]; exact (hUatt key _ z' hseen').to_observedVelocityWindow)
            (fun h1 => by
              change live.observedVelocityWindow V base.source N_in
                ⟨Real.sqrt (site.amplitude ^ base.exponent), _⟩ R_V tauₛ 1 z'
              rw [hd₀Eq]; exact (hVatt h1 key _ z' hseen').to_observedVelocityWindow)
            (fun h2 => absurd h2 (by have := t.isLt; simp only [Fin.val_castSucc]; omega))
        have hoffMask (y : X) (hy : y ∈ base.domain) (miss : y ∉ base.outerBody) : mask y = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp (fun h => miss (houter ⟨hy, h⟩))).eq_of_nhds
        have hraw : (ratesₛ t.castSucc).words j β basis D_hi e site.G site.slope site.amplitude N_in :=
          base.prepaid_geometry_of_mask_samples j β basis live (ratesₛ t.castSucc) U V Z t.castSucc N_in
            mask cut_in R_U R_V (ForcingSeedRate.fixed 0) tauₛ htauNN
            hblank hoffMask hband.2.1 (fun z' hz' => (hpts z' hz').some)
        have hsrcZ : z_a ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh
            (A.spectrum.origin c) (idx c) := by
          rw [← hbody c, ← hsamples]; exact hz_samp
        have hseenZ := (physicalGridSourceBody_spec site.atlas site.center site.scale origin mesh
          (A.spectrum.origin c) (idx c) site.smallScale).2.1 hsrcZ
        have hd₀Eq : (⟨Real.sqrt (site.amplitude ^ D_hi.exponent),
            Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = d₀ :=
          Subtype.ext (show Real.sqrt (site.amplitude ^ base.exponent) = Real.sqrt (site.amplitude ^ blockExponent r) by
            rw [hexp])
        have hMaskSpec := carrierObservationCutoffPrice_spec live N_in origin mesh hmeshLe1
          D_hi.source (idx c) d₀ hfitsCoarse D_hi.domain hblank.openDomain hblank.inChart z_a hz_dom hsrcZ tauₛ
        have hMaskNative : mask = physicalGridMask site.atlas site.center site.scale origin mesh
            D_hi.source (idx c) ∘ (e.symm : X → M) := by
          funext y; exact congrFun (hmask c) (e.symm y)
        have hMaskJet : ForcingJet N_in d₀ D_hi.domain {z_a} mask (carrierObservationCutoffPrice site.atlas N_in) := by
          rw [hMaskNative]; exact hMaskSpec.1
        by_cases hkeyIn : key ∈ (A.output.label a).support
        · obtain ⟨fee_z, hPays, hPaysAtt, hreAtt, himAtt⟩ :=
            attenuated_multiLetter_velocity_of_germ_highOrder (q := q) j β basis site phase wave
              (ratesₛ t.castSucc) N_out depthₛ (pricesₛ.det t.castSucc) A.output a base mask
              cut_in R_U R_V (ForcingSeedRate.fixed 0) tauₛ htauNN rfl
              keyOwner keyCenter keyScale key P_mom hkeyIn hCU hCV le_rfl
              hdw hband.2.1 hdetFloor hgainSub hraw hoffMask
              (fun y hy coord => hgerm y hy coord)
              z_a hz_samp (carrierObservationCutoffPrice site.atlas N_in)
              (by rw [hd₀Eq]; exact hMaskJet) hMaskSpec.2
              (by rw [hd₀Eq]; exact hUatt key D_hi.source z_a hseenZ)
              (fun h1 => by rw [hd₀Eq]; exact hVatt h1 key D_hi.source z_a hseenZ)
              (fun h2 => absurd h2 (by have := t.isLt; simp only [Fin.val_castSucc]; omega))
          have hsymmEq : (site.chart D_hi.source).symm z_a = p := hz_eq
          change mixedRate.Pays site.amplitude site.δ tauₛ (t.val + 1)
            (((keyAttenWeight site keyOwner keyCenter keyScale key ((site.chart D_hi.source).symm z_a)) ^ P_mom / C_high) * fee_z) at hPaysAtt
          rw [hsymmEq] at hPaysAtt
          refine ⟨D_hi.source, D_hi.domain, D_hi.samples, D_hi.body, fee_z, hgeom, ?_,
            fun h => False.elim (hs h), ?_⟩
          · intro _
            have hsingEq : ({(site.chart D_hi.source) p} : Set X) = {z_a} := congrArg singleton hepEq
            rw [hsingEq]
            exact ⟨hd₀Eq ▸ hreAtt, hd₀Eq ▸ himAtt⟩
          · intro _ touched
            exact ⟨hmaskSupp touched, hPays, fun _ => hPaysAtt⟩
        · obtain ⟨fee_z, hPays, hreU, himU⟩ :=
            unattenuated_multiLetter_velocity_of_germ_highOrder (q := q) j β basis site phase wave
              (ratesₛ t.castSucc) N_out depthₛ (pricesₛ.det t.castSucc) A.output a base mask
              cut_in R_U R_V (ForcingSeedRate.fixed 0) tauₛ htauNN rfl
              hdw hband.2.1 hdetFloor hgainSub hraw hoffMask
              (fun y hy coord => hgerm y hy coord)
              z_a hz_samp (carrierObservationCutoffPrice site.atlas N_in)
              (by rw [hd₀Eq]; exact hMaskJet) hMaskSpec.2
              (by rw [hd₀Eq]; exact (hUatt key D_hi.source z_a hseenZ).to_observedVelocityWindow)
              (fun h1 => by rw [hd₀Eq]; exact (hVatt h1 key D_hi.source z_a hseenZ).to_observedVelocityWindow)
              (fun h2 => absurd h2 (by have := t.isLt; simp only [Fin.val_castSucc]; omega))
          refine ⟨D_hi.source, D_hi.domain, D_hi.samples, D_hi.body, fee_z, hgeom, ?_,
            fun h => False.elim (hs h), ?_⟩
          · intro _
            have hsingEq : ({(site.chart D_hi.source) p} : Set X) = {z_a} := congrArg singleton hepEq
            rw [hsingEq]
            exact ⟨hd₀Eq ▸ hreU, hd₀Eq ▸ himU⟩
          · intro _ touched
            exact ⟨hmaskSupp touched, hPays, fun hk => False.elim (hkeyIn hk)⟩
      · refine ⟨D_hi.source, D_hi.domain, D_hi.samples, D_hi.body, 0, hgeom,
          fun h => False.elim (hocc h), fun h => False.elim (hs h), fun _ h => False.elim (hocc h)⟩
  choose owner domain samples body feeA rows using per
  let active := activeIntegerPacketModes site.chart owner body b z
  have occupied (a) (ha : a ∈ active) : p ∈ (site.chart (owner a)).symm '' body a :=
    (Finset.mem_filter.mp ha).2
  have spent : combined.Pays site.amplitude site.δ tauₛ (t.val + 1) (∑ a ∈ active, feeA a) :=
    history_fine_return_active site phase wave A.spectrum cover rooms overlap
      tauₛ htauNN pricesₛ.primaryCount cellCount single mixedRate charged loss
      p active feeA cells bill
      (fun a ha h => ⟨((rows a).2.2.1 h (occupied a ha)).1, ((rows a).2.2.1 h (occupied a ha)).2.1⟩)
      (fun a ha h => ⟨((rows a).2.2.2 h (occupied a ha)).1, ((rows a).2.2.2 h (occupied a ha)).2.1⟩)
  let activeKey := active.filter (fun a => key ∈ (A.output.label a).support)
  have spentKey : combined.Pays site.amplitude site.δ tauₛ (t.val + 1)
      (∑ a ∈ activeKey, (w_att / C_high) * feeA a) :=
    history_fine_return_active site phase wave A.spectrum cover rooms overlap
      tauₛ htauNN pricesₛ.primaryCount cellCount single mixedRate charged loss
      p activeKey (fun a => (w_att / C_high) * feeA a) cells bill
      (fun a ha h =>
        let hmem := Finset.mem_filter.mp ha
        ⟨((rows a).2.2.1 h (occupied a hmem.1)).1, ((rows a).2.2.1 h (occupied a hmem.1)).2.2 hmem.2⟩)
      (fun a ha h =>
        let hmem := Finset.mem_filter.mp ha
        ⟨((rows a).2.2.2 h (occupied a hmem.1)).1, ((rows a).2.2.2 h (occupied a hmem.1)).2.2 hmem.2⟩)
  have hAttSum : w_att * (∑ a ∈ activeKey, feeA a) ≤
      C_high * combined.value site.amplitude site.δ tauₛ (t.val + 1) := by
    have hb := spentKey.bound
    rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ hCPos] at hb
    linarith only [hb]
  let chartN : ℝ≥0 := returnedVelocityChartPrice
    (site.atlas.returnedVelocityTransition site.window site.closed site.inside N_out) N_out
  obtain ⟨O, feesM, hO, hit, hsub, hmodes, hmodesPays, hmodesAtt⟩ :=
    returned_velocity_attenuated_mode_window A.output site phase wave N_out d₀ hd₀Le1
      owner domain samples body (fun a => (rows a).1.1) (fun a => (rows a).1.2)
      chartN le_rfl combined tauₛ (t.val + 1) b z hz key feeA
      (fun a ha => (rows a).2.1 (occupied a ha)) spent hAttSum
  obtain ⟨meanFee, hmeanPays, hmeanDeriv⟩ := hMean b z hz
  have hmeanJet :
      ForcingJet N_out d₀ (site.chart b).target {z} (fun x => (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label (live.phase b) (live.wavelength b))
        (site.chart b) x none).1) meanFee ∧
      ForcingJet N_out d₀ (site.chart b).target {z} (fun x => (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label (live.phase b) (live.wavelength b))
        (site.chart b) x none).2) meanFee := by
    let htabM := WeightCarrierTable.integer A.output.weight A.output.label (live.phase b) (live.wavelength b)
    exact fullIntegerVelocityOperators_mean htabM (site.chart b)
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _) N_out d₀ (site.chart b).target {z}
      (site.chart b).open_target
      (Set.singleton_subset_iff.mpr (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz))
      Subset.rfl meanFee hmeanPays.nonneg
      (fun l hl y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hmeanDeriv l hl)
  exact letterAttenuatedVelocityWindow_of_mean_and_modes htauNN hCPos.le meanFee
    hmeanJet hmeanPays hO hit hsub hmodes hmodesPays hmodesAtt

/-- **Zero-`N_out`-growth loss bound for `stage_band0_highOrder_attenuated_return_window`**:
Whenever `meanRate.loss ≤ (cost.mean t).loss`, `R_U.loss ≤ (bookₛ.2 0).loss`,
`(1 ≤ t.val → R_V.loss ≤ (bookₛ.2 1).loss)`, `n + depthₛ ≤ cost.primaryCount.loss`, and
`growth ≤ 2 * depthₛ + 3`, the arbitrary-order output rate satisfies
`outRate.loss ≤ (bookₛ.2 t.succ).loss`! -/
theorem band0HighOrderAttenuatedRate_loss_le
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    {t : Fin 2}
    (site : MixedPhysicalSite Reg «ι» n M)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (hCnt : (n : ℝ≥0) + (nativeGridFeedbackDepth n r : ℝ≥0) ≤ cost.primaryCount.loss)
    (R_harm : ℝ≥0) (N_out : ℕ) (fixed growth : ℝ≥0)
    (hgrowth : growth ≤ ((2 * nativeGridFeedbackDepth n r + 3 : ℕ) : ℝ≥0))
    (meanRate R_U R_V : ForcingSeedRate) :
    let depthₛ := nativeGridFeedbackDepth n r
    let N_in := N_out + 3 + depthₛ
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
    let cut_in := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N_in)
    let ret := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ t.castSucc) N_out depthₛ (pricesₛ.det t.castSucc)
    let rate_in := foldedPhysicalSeedRate j N_in 1 cut_in R_U R_V (ForcingSeedRate.fixed 0) t.castSucc
    let mixedRate := highOrderMultiRate rate_in ret.2.coefficient
    let modeRate := enlargedBand0HighOrderModeRate (q := q) (t := t) j β basis site r m₀ rawRates cost
      R_harm N_out fixed growth mixedRate
    meanRate.loss ≤ (cost.mean t).loss →
    R_U.loss ≤ (bookₛ.2 0).loss →
    (1 ≤ t.val → R_V.loss ≤ (bookₛ.2 1).loss) →
    (meanRate.plus modeRate).loss ≤ (bookₛ.2 t.succ).loss := by
  intro depthₛ N_in ratesₛ pricesₛ bookₛ cut_in ret rate_in mixedRate modeRate hMeanLoss hRU hRV
  let grade₀ := quarticFeedbackBase m₀ depthₛ t.castSucc
  let offerₛ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    (ratesₛ t.castSucc) grade₀ depthₛ (pricesₛ.det t.castSucc)
  let sourceₛ := (bookₛ.1 t.castSucc).positiveRate
  have hMixedLe : mixedRate.loss ≤ (sourceₛ.times offerₛ.2).loss := by
    rw [highOrderMultiRate_loss]
    have hIn : rate_in.loss ≤ (bookₛ.1 t.castSucc).loss := by
      dsimp only [bookₛ]
      rw [prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n) t.castSucc]
      exact foldedPhysicalSeedRate_loss_le j N_in (quarticFeedbackSourceOrder m₀ depthₛ t.castSucc)
        cut_in (pricesₛ.mask t.castSucc) R_U R_V (ForcingSeedRate.fixed 0)
        (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) t.castSucc rfl hRU hRV
          (fun h => absurd h (by have := t.isLt; simp only [Fin.val_castSucc]; omega))
    exact hIn.trans (le_add_of_nonneg_right bot_le)
  have hModeLe : modeRate.loss ≤ (bookₛ.2 t.succ).loss :=
    enlargedBand0HighOrderModeRate_loss_le (q := q) (t := t) j β basis site r m₀ rawRates cost
      hCnt R_harm N_out fixed growth mixedRate hgrowth hMixedLe
  have hMeanBook : (cost.mean t).loss ≤ (bookₛ.2 t.succ).loss := by
    fin_cases t <;> exact le_max_left _ _
  exact max_le (hMeanLoss.trans hMeanBook) hModeLe

/-- **Arbitrary-Order `N_out` Cross-Stage Attenuated Return Window (`A_R` on `meshFine`)**:
Propagates `LetterAttenuatedVelocityWindow` across Cross Stage `A_R` at **ANY** output order
`N_out : ℕ` (e.g., `L₂_stage2` for W3's Stage-2 Hermite solver!), with ZERO `N_out`-growth in
`h`-loss (`outRate_R.loss ≤ (bookₛ.2 2).loss`)! -/
theorem stage_cross_highOrder_attenuated_return_window
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    {U P : Weight}
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A_R : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U P U 1 Cut)
    (hcount : A_R.mean.count = 0)
    (hallGe2 : ∀ a : Fin A_R.spectrum.count, 2 ≤ (mixedGridLabel A_R.spectrum.labels a).support.card)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (hmeshLe1 : (mesh : ℝ) ≤ 1)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r +
      2 * (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)) ≤ (mesh : ℝ))
    (hbody : ∀ c, A_R.spectrum.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (A_R.spectrum.origin c) (idx c))
    (hmask : ∀ c, (A_R.spectrum.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (A_R.spectrum.origin c) (idx c))
    (N_out : ℕ)
    (R_U R_P : ForcingSeedRate)
    (actual :
      let live := site.withMaterialPhases phase wave
      let depthₛ := nativeGridFeedbackDepth n r
      let N_in := N_out + 3 + depthₛ
      let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
      let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
      let tauₛ := parsₛ.β + parsₛ.η
      let fine := blockExponent r + 2 * parsₛ.β
      let cut_in := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N_in)
      ((∀ a : Fin A_R.spectrum.count, (mixedGridLabel A_R.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → Word,
        ∀ a : Fin A_R.spectrum.count, 2 ≤ (mixedGridLabel A_R.spectrum.labels a).support.card →
          let base := mixedGridWord live A_R.spectrum.labels A_R.spectrum.origin geometry a
          let mask := fun y : X => A_R.spectrum.partition (mixedGridCell A_R.spectrum.labels a)
            ((site.chart base.source).symm y)
          ((ratesₛ 1).words j β basis ({base.blank with seed := 1} : Word)
              (site.chart base.source) site.G site.slope site.amplitude N_in ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = fine ∧
            site.amplitude ^ parsₛ.detLoss ≤ (pricesₛ.det 1 : ℝ) * base.determinant ∧
            base.samples = A_R.spectrum.body (mixedGridCell A_R.spectrum.labels a)) ∧
          let D_hi := base.prepaidMaterialCell j live U P U 1 mask N_in cut_in R_U R_P (ForcingSeedRate.fixed 0) tauₛ
          tsupport (A_R.modes a).realField ∪ tsupport (A_R.modes a).imagField ⊆ (site.chart D_hi.source).symm '' D_hi.body ∧
          (∀ y ∈ D_hi.domain, ∀ c : Fin (criticalDim n),
            let geo := D_hi.geometry j (site.chart D_hi.source) site.G site.slope site.amplitude
            let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D_hi.forcing d.val).1
            let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D_hi.forcing d.val).2
            (fun x => ((A_R.modes a).realField ((site.chart D_hi.source).symm x) c : ℂ) +
              Complex.I * ((A_R.modes a).imagField ((site.chart D_hi.source).symm x) c : ℂ)) =ᶠ[𝓝 y]
              fun x => materialIntegerPhase D_hi.label D_hi.phase D_hi.wavelength x *
                integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x)))
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave A_R.spectrum cover)
    (overlap : ∀ x, (A_R.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (charged : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss : ℝ) ≤ (cost.primaryCount.loss : ℝ) *
      ((pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β +
       (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).η))
    (width : site.exponent = blockExponent r +
      2 * (pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost).β)
    (keyOwner : Reg → «ι») (keyCenter : Reg → E n) (keyScale : Reg → Pos) (P_mom : ℕ)
    {C_U C_P : ℝ} (hCU : 0 ≤ C_U) (hCP : 0 ≤ C_P) :
    let live := site.withMaterialPhases phase wave
    let depthₛ := nativeGridFeedbackDepth n r
    let N_in := N_out + 3 + depthₛ
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let windowsₛ : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let parsₛ := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas windowsₛ r m₀ rawRates cost
    let tauₛ := parsₛ.β + parsₛ.η
    let fine := blockExponent r + 2 * parsₛ.β
    let cut_in := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N_in)
    let ret := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 1) N_out depthₛ (pricesₛ.det 1)
    let rate_in := foldedPhysicalSeedRate j N_in 1 cut_in R_U R_P (ForcingSeedRate.fixed 0) 1
    let mixedRate_R := highOrderMultiRate rate_in ret.2.coefficient
    let chartN : ℝ≥0 := returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside N_out) N_out
    let many_R := mixedActiveSeedRate 3 pricesₛ.primaryCount
      (ForcingSeedRate.fixed (nativeGridCountRate «ι» n)) mixedRate_R
    let outRate_R := (cost.mean 1).plus ((ForcingSeedRate.fixed chartN).times many_R)
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let C_high_R := max 1 (2 * max C_U (max C_P 0))
    ret.1 * ((pricesₛ.det 1 : ℝ) * site.amplitude ^ (physicalFeedbackGain r)) ≤ 1 →
    (∀ key : Reg, ∀ o z, z ∈ site.obs o →
      LetterAttenuatedVelocityWindow live U o N_in P_mom meshFine R_U tauₛ 0
        keyOwner keyCenter keyScale key C_U z) →
    (∀ key : Reg, ∀ o z, z ∈ site.obs o →
      LetterAttenuatedVelocityWindow live P o N_in P_mom meshFine R_P tauₛ 1
        keyOwner keyCenter keyScale key C_P z) →
    ∀ key : Reg, ∀ b z, z ∈ site.obs b →
      LetterAttenuatedVelocityWindow live A_R.output b N_out P_mom meshFine outRate_R tauₛ 2
        keyOwner keyCenter keyScale key C_high_R z := by
  classical
  intro live depthₛ N_in ratesₛ windowsₛ pricesₛ parsₛ tauₛ fine cut_in ret rate_in mixedRate_R
    chartN many_R outRate_R meshFine C_high_R hgainSubCap hUatt hPatt key b z hz
  let p := (site.chart b).symm z
  let w_att : ℝ := (keyAttenWeight site keyOwner keyCenter keyScale key p) ^ P_mom
  have hw1 : 1 ≤ w_att := one_le_pow₀ (one_le_keyAttenWeight site keyOwner keyCenter keyScale key p)
  have hwPos : 0 < w_att := zero_lt_one.trans_le hw1
  have hC1 : 1 ≤ C_high_R := le_max_left _ _
  have hCPos : 0 < C_high_R := zero_lt_one.trans_le hC1
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have htauNN : 0 ≤ tauₛ := add_nonneg parsₛ.beta_pos.le parsₛ.eta_pos.le
  have hfineNN : 0 ≤ fine := add_nonneg (blockExponent_pos r).le (mul_nonneg (by norm_num) parsₛ.beta_pos.le)
  have hfineLe1 : (meshFine : ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small hfineNN)).trans_eq Real.sqrt_one
  let zeroRate : ForcingSeedRate := ⟨0, 0⟩
  have hcellZero : zeroRate.Pays site.amplitude site.δ tauₛ 0
      ((∑ c ∈ (∅ : Finset Cut), 8 * (A_R.spectrum.palette c).card : ℕ) : ℝ) := by
    simp only [Finset.sum_empty, Nat.cast_zero]
    exact ⟨le_rfl, zeroRate.value_nonneg site.positive.le hδPos.le tauₛ 0⟩
  have per (a : Fin A_R.spectrum.count) :
      ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
        let e := site.chart o
        let T := WeightCarrierTable.integer A_R.output.weight A_R.output.label (live.phase o) (live.wavelength o)
        ((IsOpen domain ∧ body ⊆ sample ∧ sample ⊆ domain ∧
          domain ⊆ e.target ∧ e.symm '' body ⊆ site.window o) ∧
          tsupport (A_R.modes a).realField ∪ tsupport (A_R.modes a).imagField ⊆ e.symm '' body) ∧
        (p ∈ e.symm '' body →
          ForcingJet N_out meshFine domain {e p} (fun x => (fullIntegerVelocityOperators T e x (some a)).1) f ∧
          ForcingJet N_out meshFine domain {e p} (fun x => (fullIntegerVelocityOperators T e x (some a)).2) f) ∧
        (p ∈ e.symm '' body →
          p ∈ tsupport (A_R.spectrum.partition (mixedGridCell A_R.spectrum.labels a)) ∧
          mixedRate_R.Pays site.amplitude site.δ tauₛ 2 f ∧
          (key ∈ (A_R.output.label a).support →
            mixedRate_R.Pays site.amplitude site.δ tauₛ 2 ((w_att / C_high_R) * f))) := by
    have ha : 2 ≤ (mixedGridLabel A_R.spectrum.labels a).support.card := hallGe2 a
    rcases actual with pure | ⟨geometry, rows⟩
    · exact False.elim (Nat.not_succ_le_self 1 (ha.trans (pure a)))
    let base := mixedGridWord live A_R.spectrum.labels A_R.spectrum.origin geometry a
    let c := mixedGridCell A_R.spectrum.labels a
    let e := site.chart base.source
    let mask := fun y : X => A_R.spectrum.partition c (e.symm y)
    let D_hi := base.prepaidMaterialCell j live U P U 1 mask N_in cut_in R_U R_P (ForcingSeedRate.fixed 0) tauₛ
    obtain ⟨⟨hblank, houter, hinside, hexp, hfloor, hsamples⟩, hcarried, hgerm⟩ := rows a ha
    have killed (y : X) (dead : mask y = 0) : D_hi.forcing.1 y = 0 ∧ D_hi.forcing.2 y = 0 := by
      simp only [D_hi, MixedIntegerWord.prepaidMaterialCell, MixedIntegerWord.withFoldedSource,
        quarticFoldedSourceRows, dead, zero_smul, and_self]
    have placed : D_hi.body ⊆ D_hi.outerBody := by
      apply mixedWordBody_subset D_hi.forcing hblank.compact.isClosed
      intro y hy outside
      exact killed y (notMem_tsupport_iff_eventuallyEq.mp (fun h => outside (houter ⟨hy, h⟩))).eq_of_nhds
    have hbodySample : D_hi.body ⊆ D_hi.samples := placed.trans hblank.sampledBody
    have htarget : D_hi.body ⊆ e.target := hbodySample.trans (hblank.sample.trans hblank.inChart)
    have hgeom : (IsOpen D_hi.domain ∧ D_hi.body ⊆ D_hi.samples ∧ D_hi.samples ⊆ D_hi.domain ∧
        D_hi.domain ⊆ e.target ∧ e.symm '' D_hi.body ⊆ site.window D_hi.source) ∧
        tsupport (A_R.modes a).realField ∪ tsupport (A_R.modes a).imagField ⊆ e.symm '' D_hi.body :=
      ⟨⟨hblank.openDomain, hbodySample, hblank.sample, hblank.inChart,
        (Set.image_mono placed).trans hinside⟩, hcarried⟩
    have hmaskSupp : e.symm '' D_hi.body ⊆ tsupport (A_R.spectrum.partition c) :=
      mixedWordBody_subset_material_support e D_hi (A_R.spectrum.partition c) htarget
        (fun y _ zero => killed y zero)
    by_cases hocc : p ∈ e.symm '' D_hi.body
    · obtain ⟨z_a, hz_body, hz_eq⟩ := hocc
      have hz_samp : z_a ∈ D_hi.samples := hbodySample hz_body
      have hz_dom : z_a ∈ D_hi.domain := hblank.sample hz_samp
      have hz_targ : z_a ∈ e.target := hblank.inChart hz_dom
      have hepEq : e p = z_a := by rw [← hz_eq]; exact e.right_inv hz_targ
      have hband := prepaid_nativeGrid_band parsₛ site.positive site.small
        (pricesₛ.determinant 1).property hfloor (Or.inr hexp)
      have hdelta : site.δ = site.amplitude ^ fine := congrArg (fun x : ℝ => site.amplitude ^ x) width
      have hdw : site.δ ≤ site.amplitude ^ D_hi.exponent := hdelta.trans_le hband.1
      have hdetFloor : site.δ ^ (1 / 2 : ℝ) ≤ (pricesₛ.det 1 : ℝ) * D_hi.determinant := by
        rw [hdelta]; exact hband.2.2.2.1
      have hgainSub : ret.1 * (site.amplitude ^ D_hi.exponent /
          (Real.sqrt (site.amplitude ^ D_hi.exponent) * D_hi.determinant)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hband.2.2.2.2
          (zero_le_one.trans (subsetGermReturn_bounds (κ := Reg) («ι» := «ι») (q := q) (M := M)
            j β basis (ratesₛ 1) N_out depthₛ (pricesₛ.det 1)).1)).trans hgainSubCap
      have hpts : ∀ z' ∈ base.samples ∩ tsupport mask,
          Nonempty (MixedCellPointTables base live U P U 1 N_in mask
            cut_in R_U R_P (ForcingSeedRate.fixed 0) tauₛ z') := by
        intro z' hz'
        have hsrc' : z' ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh
            (A_R.spectrum.origin c) (idx c) := by
          rw [← hbody c, ← hsamples]; exact hz'.1
        have hseen' := (physicalGridSourceBody_spec site.atlas site.center site.scale origin mesh
          (A_R.spectrum.origin c) (idx c) site.smallScale).2.1 hsrc'
        have hnative : mask = physicalGridMask site.atlas site.center site.scale origin mesh
            (A_R.spectrum.origin c) (idx c) ∘ (e.symm : X → M) := by
          funext y; exact congrFun (hmask c) (e.symm y)
        have hfit' : Real.sqrt (site.amplitude ^ base.exponent) ≤ (mesh : ℝ) := by
          rw [hexp]; exact hfitsFine
        have hfineEq : (⟨Real.sqrt (site.amplitude ^ base.exponent),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = meshFine :=
          Subtype.ext (show Real.sqrt (site.amplitude ^ base.exponent) = Real.sqrt (site.amplitude ^ fine) by
            rw [hexp])
        rw [hnative]
        exact base.observedGridPointTable live origin mesh (idx c) N_in hmeshLe1 hfit'
          hblank.openDomain hblank.inChart z' (hblank.sample hz'.1) hsrc' U P U 1
          R_U R_P (ForcingSeedRate.fixed 0) tauₛ
          (by
            change live.observedVelocityWindow U base.source N_in
              ⟨Real.sqrt (site.amplitude ^ base.exponent), _⟩ R_U tauₛ 0 z'
            rw [hfineEq]; exact (hUatt key _ z' hseen').to_observedVelocityWindow)
          (fun _ => by
            change live.observedVelocityWindow P base.source N_in
              ⟨Real.sqrt (site.amplitude ^ base.exponent), _⟩ R_P tauₛ 1 z'
            rw [hfineEq]; exact (hPatt key _ z' hseen').to_observedVelocityWindow)
          (fun h2 => absurd h2 (by decide))
      have hoffMask (y : X) (hy : y ∈ base.domain) (miss : y ∉ base.outerBody) : mask y = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => miss (houter ⟨hy, h⟩))).eq_of_nhds
      have hraw : (ratesₛ 1).words j β basis D_hi e site.G site.slope site.amplitude N_in :=
        base.prepaid_geometry_of_mask_samples j β basis live (ratesₛ 1) U P U 1 N_in
          mask cut_in R_U R_P (ForcingSeedRate.fixed 0) tauₛ htauNN
          hblank hoffMask hband.2.1 (fun z' hz' => (hpts z' hz').some)
      have hsrcZ : z_a ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh
          (A_R.spectrum.origin c) (idx c) := by
        rw [← hbody c, ← hsamples]; exact hz_samp
      have hseenZ := (physicalGridSourceBody_spec site.atlas site.center site.scale origin mesh
        (A_R.spectrum.origin c) (idx c) site.smallScale).2.1 hsrcZ
      have hfineEq : (⟨Real.sqrt (site.amplitude ^ D_hi.exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = meshFine :=
        Subtype.ext (show Real.sqrt (site.amplitude ^ base.exponent) = Real.sqrt (site.amplitude ^ fine) by
          rw [hexp])
      have hMaskSpec := carrierObservationCutoffPrice_spec live N_in origin mesh hmeshLe1
        D_hi.source (idx c) meshFine hfitsFine D_hi.domain hblank.openDomain hblank.inChart z_a hz_dom hsrcZ tauₛ
      have hMaskNative : mask = physicalGridMask site.atlas site.center site.scale origin mesh
          D_hi.source (idx c) ∘ (e.symm : X → M) := by
        funext y; exact congrFun (hmask c) (e.symm y)
      have hMaskJet : ForcingJet N_in meshFine D_hi.domain {z_a} mask (carrierObservationCutoffPrice site.atlas N_in) := by
        rw [hMaskNative]; exact hMaskSpec.1
      by_cases hkeyIn : key ∈ (A_R.output.label a).support
      · obtain ⟨fee_z, hPays, hPaysAtt, hreAtt, himAtt⟩ :=
          attenuated_multiLetter_velocity_of_germ_highOrder (q := q) j β basis site phase wave
            (ratesₛ 1) N_out depthₛ (pricesₛ.det 1) A_R.output a base mask
            cut_in R_U R_P (ForcingSeedRate.fixed 0) tauₛ htauNN rfl
            keyOwner keyCenter keyScale key P_mom hkeyIn hCU hCP le_rfl
            hdw hband.2.1 hdetFloor hgainSub hraw hoffMask
            (fun y hy coord => hgerm y hy coord)
            z_a hz_samp (carrierObservationCutoffPrice site.atlas N_in)
            (by rw [hfineEq]; exact hMaskJet) hMaskSpec.2
            (by rw [hfineEq]; exact hUatt key D_hi.source z_a hseenZ)
            (fun _ => by rw [hfineEq]; exact hPatt key D_hi.source z_a hseenZ)
            (fun h2 => absurd h2 (by decide))
        have hsymmEq : (site.chart D_hi.source).symm z_a = p := hz_eq
        change mixedRate_R.Pays site.amplitude site.δ tauₛ 2
          (((keyAttenWeight site keyOwner keyCenter keyScale key ((site.chart D_hi.source).symm z_a)) ^ P_mom / C_high_R) * fee_z) at hPaysAtt
        rw [hsymmEq] at hPaysAtt
        refine ⟨D_hi.source, D_hi.domain, D_hi.samples, D_hi.body, fee_z, hgeom, ?_, ?_⟩
        · intro _
          have hsingEq : ({(site.chart D_hi.source) p} : Set X) = {z_a} := congrArg singleton hepEq
          rw [hsingEq]
          exact ⟨hfineEq ▸ hreAtt, hfineEq ▸ himAtt⟩
        · intro touched
          exact ⟨hmaskSupp touched, hPays, fun _ => hPaysAtt⟩
      · obtain ⟨fee_z, hPays, hreU, himU⟩ :=
          unattenuated_multiLetter_velocity_of_germ_highOrder (q := q) j β basis site phase wave
            (ratesₛ 1) N_out depthₛ (pricesₛ.det 1) A_R.output a base mask
            cut_in R_U R_P (ForcingSeedRate.fixed 0) tauₛ htauNN rfl
            hdw hband.2.1 hdetFloor hgainSub hraw hoffMask
            (fun y hy coord => hgerm y hy coord)
            z_a hz_samp (carrierObservationCutoffPrice site.atlas N_in)
            (by rw [hfineEq]; exact hMaskJet) hMaskSpec.2
            (by rw [hfineEq]; exact (hUatt key D_hi.source z_a hseenZ).to_observedVelocityWindow)
            (fun _ => by rw [hfineEq]; exact (hPatt key D_hi.source z_a hseenZ).to_observedVelocityWindow)
            (fun h2 => absurd h2 (by decide))
        refine ⟨D_hi.source, D_hi.domain, D_hi.samples, D_hi.body, fee_z, hgeom, ?_, ?_⟩
        · intro _
          have hsingEq : ({(site.chart D_hi.source) p} : Set X) = {z_a} := congrArg singleton hepEq
          rw [hsingEq]
          exact ⟨hfineEq ▸ hreU, hfineEq ▸ himU⟩
        · intro touched
          exact ⟨hmaskSupp touched, hPays, fun hk => False.elim (hkeyIn hk)⟩
    · refine ⟨D_hi.source, D_hi.domain, D_hi.samples, D_hi.body, 0, hgeom,
        fun h => False.elim (hocc h), fun h => False.elim (hocc h)⟩
  choose owner domain samples body feeA rows using per
  let active := activeIntegerPacketModes site.chart owner body b z
  have occupied (a) (ha : a ∈ active) : p ∈ (site.chart (owner a)).symm '' body a :=
    (Finset.mem_filter.mp ha).2
  have hcombEq : (zeroRate.times zeroRate).plus many_R = many_R := by
    cases many_R with
    | mk c l =>
      ext <;> simp [zeroRate, ForcingSeedRate.times, ForcingSeedRate.plus]
  have spent : many_R.Pays site.amplitude site.δ tauₛ 2 (∑ a ∈ active, feeA a) := by
    rw [← hcombEq]
    exact history_fine_return_active (i := (1 : Fin 3)) site phase wave A_R.spectrum cover rooms overlap
      tauₛ htauNN pricesₛ.primaryCount zeroRate zeroRate mixedRate_R charged loss
      p active feeA ∅ hcellZero
      (fun a _ h => False.elim (Nat.not_succ_le_self 1 ((hallGe2 a).trans h)))
      (fun a ha _ => ⟨((rows a).2.2 (occupied a ha)).1, ((rows a).2.2 (occupied a ha)).2.1⟩)
  let activeKey := active.filter (fun a => key ∈ (A_R.output.label a).support)
  have spentKey : many_R.Pays site.amplitude site.δ tauₛ 2 (∑ a ∈ activeKey, (w_att / C_high_R) * feeA a) := by
    rw [← hcombEq]
    exact history_fine_return_active (i := (1 : Fin 3)) site phase wave A_R.spectrum cover rooms overlap
      tauₛ htauNN pricesₛ.primaryCount zeroRate zeroRate mixedRate_R charged loss
      p activeKey (fun a => (w_att / C_high_R) * feeA a) ∅ hcellZero
      (fun a _ h => False.elim (Nat.not_succ_le_self 1 ((hallGe2 a).trans h)))
      (fun a ha _ =>
        let hmem := Finset.mem_filter.mp ha
        ⟨((rows a).2.2 (occupied a hmem.1)).1, ((rows a).2.2 (occupied a hmem.1)).2.2 hmem.2⟩)
  have hAttSum : w_att * (∑ a ∈ activeKey, feeA a) ≤ C_high_R * many_R.value site.amplitude site.δ tauₛ 2 := by
    have hb := spentKey.bound
    rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ hCPos] at hb
    linarith only [hb]
  obtain ⟨O, feesM, hO, hit, hsub, hmodes, hmodesPays, hmodesAtt⟩ :=
    returned_velocity_attenuated_mode_window A_R.output site phase wave N_out meshFine hfineLe1
      owner domain samples body (fun a => (rows a).1.1) (fun a => (rows a).1.2)
      chartN le_rfl many_R tauₛ 2 b z hz key feeA
      (fun a ha => (rows a).2.1 (occupied a ha)) spent hAttSum
  have hmeanZero : A_R.output.weight.mean = 0 := by
    change (∑ i ∈ (Finset.univ : Finset (Fin A_R.mean.count)), (A_R.mean.summands i).field) = 0
    have hE : IsEmpty (Fin A_R.mean.count) := by rw [hcount]; infer_instance
    exact Finset.sum_eq_zero fun i _ => IsEmpty.elim hE i
  have hmeanJet :
      ForcingJet N_out meshFine (site.chart b).target {z} (fun x => (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A_R.output.weight A_R.output.label (live.phase b) (live.wavelength b))
        (site.chart b) x none).1) 0 ∧
      ForcingJet N_out meshFine (site.chart b).target {z} (fun x => (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A_R.output.weight A_R.output.label (live.phase b) (live.wavelength b))
        (site.chart b) x none).2) 0 := by
    let htabM := WeightCarrierTable.integer A_R.output.weight A_R.output.label (live.phase b) (live.wavelength b)
    exact fullIntegerVelocityOperators_mean htabM (site.chart b)
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _) N_out meshFine (site.chart b).target {z}
      (site.chart b).open_target
      (Set.singleton_subset_iff.mpr (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz))
      Subset.rfl 0 le_rfl (fun l _ y _ => by
        change (meshFine : ℝ) ^ l * ‖iteratedFDeriv ℝ (l + 1) (A_R.output.weight.mean ∘ (site.chart b).symm) y‖ ≤ 0
        rw [hmeanZero]
        change (meshFine : ℝ) ^ l * ‖iteratedFDeriv ℝ (l + 1) (fun _ : X => (0 : E (criticalDim n))) y‖ ≤ 0
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0 : E (criticalDim n)), Pi.zero_apply, norm_zero, mul_zero])
  have hmeanPays : (cost.mean 1).Pays site.amplitude site.δ tauₛ 2 0 :=
    ⟨le_rfl, (cost.mean 1).value_nonneg site.positive.le hδPos.le tauₛ 2⟩
  exact letterAttenuatedVelocityWindow_of_mean_and_modes htauNN hCPos.le 0
    hmeanJet hmeanPays hO hit hsub hmodes hmodesPays hmodesAtt

/-- **Zero-`N_out`-growth loss bound for `stage_cross_highOrder_attenuated_return_window`**:
Whenever `R_U.loss ≤ (bookₛ.2 0).loss` and `R_P.loss ≤ (bookₛ.2 1).loss`, the arbitrary-order
Cross-Stage output rate satisfies `outRate_R.loss ≤ (bookₛ.2 2).loss`! -/
theorem crossHighOrderAttenuatedRate_loss_le
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (N_out : ℕ) (R_U R_P : ForcingSeedRate) :
    let depthₛ := nativeGridFeedbackDepth n r
    let N_in := N_out + 3 + depthₛ
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let pricesₛ := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let bookₛ := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
    let cut_in := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N_in)
    let ret := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 1) N_out depthₛ (pricesₛ.det 1)
    let rate_in := foldedPhysicalSeedRate j N_in 1 cut_in R_U R_P (ForcingSeedRate.fixed 0) 1
    let mixedRate_R := highOrderMultiRate rate_in ret.2.coefficient
    let chartN : ℝ≥0 := returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside N_out) N_out
    let many_R := mixedActiveSeedRate 3 pricesₛ.primaryCount
      (ForcingSeedRate.fixed (nativeGridCountRate «ι» n)) mixedRate_R
    let outRate_R := (cost.mean 1).plus ((ForcingSeedRate.fixed chartN).times many_R)
    R_U.loss ≤ (bookₛ.2 0).loss →
    R_P.loss ≤ (bookₛ.2 1).loss →
    outRate_R.loss ≤ (bookₛ.2 2).loss := by
  intro depthₛ N_in ratesₛ pricesₛ bookₛ cut_in ret rate_in mixedRate_R chartN many_R outRate_R hRU hRP
  let grade₁ := quarticFeedbackBase m₀ depthₛ 1
  let offer₁ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    (ratesₛ 1) grade₁ depthₛ (pricesₛ.det 1)
  let source₁ := (bookₛ.1 1).positiveRate
  have hMixedLe : mixedRate_R.loss ≤ (source₁.times offer₁.2).loss := by
    rw [highOrderMultiRate_loss]
    have hIn : rate_in.loss ≤ (bookₛ.1 1).loss := by
      dsimp only [bookₛ]
      rw [prepaidGridBook_stage (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n) 1]
      exact foldedPhysicalSeedRate_loss_le j N_in (quarticFeedbackSourceOrder m₀ depthₛ 1)
        cut_in (pricesₛ.mask 1) R_U R_P (ForcingSeedRate.fixed 0)
        (bookₛ.2 0) (bookₛ.2 1) (bookₛ.2 2) 1 rfl hRU (fun _ => hRP) (fun h => absurd h (by decide))
    exact hIn.trans (le_add_of_nonneg_right bot_le)
  have hBook2 : (bookₛ.2 2).loss =
      max (cost.mean 1).loss
        (mixedActiveSeedRate 3 pricesₛ.primaryCount (ForcingSeedRate.fixed (nativeGridCountRate «ι» n))
          (source₁.times offer₁.2)).loss := by
    change max (cost.mean 1).loss (0 + (3 : ℕ) * pricesₛ.primaryCount.loss + (0 + _)) =
      max (cost.mean 1).loss (0 + (3 : ℕ) * pricesₛ.primaryCount.loss + _)
    simp only [zero_add]
    rfl
  rw [hBook2]
  change max (cost.mean 1).loss
    (0 + ((0 + (3 : ℕ) * pricesₛ.primaryCount.loss) + mixedRate_R.loss)) ≤
    max (cost.mean 1).loss
      ((0 + (3 : ℕ) * pricesₛ.primaryCount.loss) + (source₁.times offer₁.2).loss)
  rw [zero_add]
  exact max_le_max le_rfl (add_le_add le_rfl hMixedLe)

end HighOrderStageAttenuation

#print axioms forcingJet_comp_chart
#print axioms ownerMask_forcingJet_at_any_owner
#print axioms forcingSeedRate_value_le_mul_positiveRate
#print axioms foldedPhysicalSeedRate_loss_le
#print axioms quarticFoldedSourceRows_attenuated_for_weighted_hermite
#print axioms unattenuated_multiLetter_velocity_of_germ_highOrder
#print axioms attenuated_multiLetter_velocity_of_germ_highOrder
#print axioms stage_band0_highOrder_attenuated_return_window
#print axioms band0HighOrderAttenuatedRate_loss_le
#print axioms stage_cross_highOrder_attenuated_return_window
#print axioms crossHighOrderAttenuatedRate_loss_le

end CriticalEmbedding.Feedback.Neon2HighOrderAttenuationBridge
