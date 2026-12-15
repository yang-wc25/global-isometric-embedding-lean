import CriticalEmbedding.Feedback.NeonHighDegreeCarrierStage
import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry

/-!
# Displaced formal-mean polynomial lift, `ker(II_G)` compatibility, and arbitrary-mass material grid assembly

This module closes the two remaining premises of `carrierStageInput_of_prepaid_cells`
(and adds the canonical degree-2 counterpart `deg2StageInput_of_prepaid_cells`) for both
carrier-preserving displaced weights `displacedPair U B y` (`d₀ = 2`, `mass ≤ 4`) and
`displacedModes U B C x y` (`d₀ = 3`, `mass ≤ 6`):

## Summary of proved results

1. **Exact normal-mean linearity & `ker(II_G)` compatibility (Section 1)**:
   - `NormalMeanChart.scale`, `NormalMeanReading.scale`, `QuarticComponentJet.scale`,
     `QuarticComponentJet.add`, `meanObservationPrice_const_smul_le`,
     `meanObservationPrice_add_le`, `meanObservationPrice_concat_scaled_le`.
   - `normalMeanReading_vanishes_on_asymptotic`: whenever the normal second fundamental form
     `II_G(z)(u, v) = 0`, every `NormalMeanReading` (and every finite sum of them) vanishes
     identically at `(u, v, z)`.

2. **Exact polynomial decomposition of `formalMean` & `RemainingMeanErrors` lift (Section 2)**:
   - `pairGramMean_self_nonneg`: for every `W : MixedPhysicalWeight κ n M` and tangent vector
     `u : E n`, the zero-frequency resonant self-Gram satisfies `0 ≤ pairGramMean L W W b u u z`.
   - `pairGramMean_displacedPair_left/right`, `pairGramMean_displacedModes_left/right`: exact
     bilinearity of `pairGramMean` on `displacedPair U B y` and `displacedModes U B C x y`.
   - `formalMean_displacedPair` (3-term exact quadratic polynomial in `y`),
     `formalMean_displacedModes` (6-term exact quadratic polynomial in `(x, y)`),
     `formalMean_displacedModes_stageBasis` (stage-0/1/2 basis separating `(x - y^2) g_0(B)`),
     and `formalMean_three_wing_polarization` (exact algebraic recovery of stage-2 `formalMean`).
   - `BaseMeanPacket` linear algebra (`.scale`, `.add`, `.congr`, `.toRemainingMeanErrors`),
     `displacedPair_meanPacket` (3 base pairs → `O(1)` budgets for `|y| ≤ 2 * L.δ^(3/2)`), and
     `displacedModes_meanPacket` (6 base pairs → `O(1)` budgets across all 3 wings `Wing t x y`
     with `0 < t ≤ L.δ^3`).
   - **Explicit `ker(II_G)` diagnosis**: since `|y| ~ δ^(3/2)` and `|x| ~ δ^3` cancel
     `‖DB‖ ~ δ^(-3/2)` and `‖DC‖ ~ δ^(-3)`, each of `y² g_0(B, B)`, `x cross_0(U, C)`,
     `xy cross_0(B, C)`, `x² g_0(C, C)` has size `O(1) ≫ h^(1+1/8)`. Because
     `pairGramMean L B B b u u z ≥ 0` while `normalMeanReading_vanishes_on_asymptotic` forces
     any `NormalMeanReading` to vanish on `II_G(u, u) = 0`, any nonzero `ker(II_G)` component
     of `g_0(B, B)` or `g_0(C, C)` cannot be absorbed into `NormalMeanReading` error alone
     without `ker(II_G)`-rebalancing of `U` (or vanishing of those resonant self-Grams on `ker(II_G)`).

3. **Arbitrary-mass material grid word geometry (`massCap = M`, covering `d₀ = 2, M = 4` and
   `d₀ = 3, M = 6`) (Section 3)**:
   - `MixedPhysicalSite.materialWord_unitGeometry_at_mass`,
     `exists_materialWord_unitGeometry_at_mass`, `MaterialWordPatch.Measured.unitBlank_at_mass`,
     `exists_carrier_materialGrid_unitBlanks` (arbitrary `d₀`, `mass ≤ 2 * d₀`), and
     `exists_deg2_materialGrid_unitBlanks` (`d₀ = 2`, canonical `R.buffered.words`).
   - `mixed_carrier_nominal_gap_on_open_ball_at_mass` (via single-letter phase collapse),
     `MaterialGridKernelCosts.atMass`, `materialKernelChart_minor_at_mass`,
     `materialGridCarrier_measured_at_mass`, `MaterialGridWordReceiptAtMass`,
     `exists_materialGridWordReceipt_at_mass`, and `exists_carrier_selected_material_grid_geometry`.

4. **End-to-end site-level grid + base-mean assembly (Section 4)**:
   - `deg2StageInput_of_prepaid_cells` (canonical `R.words` & `mixedUnitFees`),
   - `carrierStageInput_of_material_grid_and_meanPacket`,
   - `quadratic_solve_of_displacedPair_material_grid` (**Bridge A**, `d₀ = 2`, `mass ≤ 4`),
   - `physical_packet_of_displaced_material_grid_and_base_means` (**Bridge B**, `d₀ = 3`,
     `mass ≤ 6` → `PhysicalQuarticPacketSolve`).
-/

noncomputable section

open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
  NewBatch09 CriticalEmbedding.Phase1
open NeonFourthDisplaced NeonHighDegreeCarrier

namespace NeonDisplacedMeanGrid

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev ndmglDualSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := ℝ)

attribute [local instance 2300] ndmglDualSeminorm

private abbrev ndmglFormSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] ℝ)

attribute [local instance 2300] ndmglFormSeminorm

/-! ### Section 1: Normal-mean scaling/sum algebra, `QuarticComponentJet` algebra, and `ker(II_G)` compatibility -/

section NormalMeanAlgebra

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))

/-- Scale a smooth `QuarticMeanField` by a real constant. -/
def scaleMeanField (c : ℝ) (P : QuarticMeanField n M) : QuarticMeanField n M where
  field := c • P.field
  smooth := contMDiff_const_rescale P.field P.smooth c

/-- Scale a `NormalMeanChart`'s forcing covector by a real constant. -/
def scaleNormalMeanChart {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (Ch : NormalMeanChart (n := n) S k F e σ) (c : ℝ) :
    NormalMeanChart (n := n) S k F e σ :=
  { Ch with
    forcing := fun z ↦ c • Ch.forcing z
    forcingSmooth := Ch.forcingSmooth.const_smul c
    vanishes := fun z hz off ↦ by rw [Ch.vanishes z hz off, smul_zero] }

omit [ChartedSpace X M] [IsManifold IM ∞ M] in
private theorem scaleNormalMeanChart_position {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (Ch : NormalMeanChart (n := n) S k F e σ) (c : ℝ) (z : X) :
    (scaleNormalMeanChart Ch c).position z = c • Ch.position z := by
  have hcoeff : (scaleNormalMeanChart Ch c).coefficient z = c • Ch.coefficient z := by
    apply ContinuousLinearMap.ext
    intro w
    change ((-1 / 2 : ℝ) • ((c • Ch.forcing z).comp (metricRowRightInverse (Ch.metric z) (Ch.row z)))) w =
      (c • ((-1 / 2 : ℝ) • ((Ch.forcing z).comp (metricRowRightInverse (Ch.metric z) (Ch.row z))))) w
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    ring
  change Ch.frame z ((InnerProductSpace.toDual ℝ (E k)).symm ((scaleNormalMeanChart Ch c).coefficient z)) =
    c • Ch.frame z ((InnerProductSpace.toDual ℝ (E k)).symm (Ch.coefficient z))
  rw [hcoeff, map_smul, map_smul]

omit [ChartedSpace X M] [IsManifold IM ∞ M] in
private theorem tsupport_const_smul_subset_mean {f : M → Y} (c : ℝ) :
    tsupport (c • f) ⊆ tsupport f :=
  closure_minimal ((Function.support_const_smul_subset c f).trans subset_closure) isClosed_closure

/-- `NormalMeanReading` is unconditionally closed under scalar multiplication by any `c : ℝ`. -/
theorem NormalMeanReading.scale {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {P : QuarticMeanField n M} {O : Set X} {read : X → X → X → ℝ}
    (h : NormalMeanReading F e σ P O read) (c : ℝ) :
    NormalMeanReading F e σ (scaleMeanField c P) O (fun u v z ↦ c * read u v z) := by
  cases h with
  | active Ch inside same ann =>
    have hD := NormalMeanReading.active (P := scaleMeanField c P) (scaleNormalMeanChart Ch c) inside
      (fun z hz ↦ by
        change c • P.field (e.symm z) = (scaleNormalMeanChart Ch c).position z
        rw [scaleNormalMeanChart_position]
        exact congrArg (c • ·) (same hz))
      (fun z hz q hq ↦ by
        change c * Ch.forcing z q = 0
        rw [ann z hz q hq, mul_zero])
    simpa only [scaleNormalMeanChart, smul_apply, smul_eq_mul] using hD
  | inactive outside =>
    have hinact := NormalMeanReading.inactive (F := F) (e := e) (σ := σ)
      (P := scaleMeanField c P) (O := O)
      (fun z hz hmem ↦ outside z hz (tsupport_const_smul_subset_mean c hmem))
    have hzero : (fun _ _ _ : X ↦ (0 : ℝ)) = (fun u v z : X ↦ c * (0 : ℝ)) := by
      funext _ _ _; ring
    rwa [hzero] at hinact

/-- **Exact `ker(II_G)` / asymptotic-direction obstruction**:
whenever the normal second fundamental form `II_G(z)(u, v)` vanishes, every `NormalMeanReading`
vanishes identically at `(u, v, z)`. -/
theorem normalMeanReading_vanishes_on_asymptotic {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {P : QuarticMeanField n M} {O : Set X} {read : X → X → X → ℝ}
    (h : NormalMeanReading F e σ P O read) {z : X} (hz : z ∈ O) (u v : X)
    (hasym : (LinearMap.range (fderiv ℝ (F ∘ (e.symm : X → M)) z).toLinearMap)ᗮ.starProjection
      (fderiv ℝ (fderiv ℝ (F ∘ (e.symm : X → M))) z u v) = 0) :
    read u v z = 0 := by
  cases h with
  | active Ch inside same ann =>
    have hker : Ch.stress.symm (symmetricSquareProduct X u v) ∈ (Ch.row z).ker := by
      change Ch.row z (Ch.stress.symm (symmetricSquareProduct X u v)) = 0
      rw [Ch.shape z (inside hz) u v, hasym, map_zero, smul_zero]
    exact ann z hz _ hker
  | inactive _ => rfl

/-- Any finite sum of `NormalMeanReading`s also vanishes identically on every direction `(u, v)`
with `II_G(z)(u, v) = 0`. -/
theorem normalMeanReading_sum_vanishes_on_asymptotic {α : Type*} {F : M → Y}
    {e : OpenPartialHomeomorph M X} {σ : ℝ} {I : Finset α}
    {P : α → QuarticMeanField n M} {O : Set X} {read : α → X → X → X → ℝ}
    (h : ∀ a ∈ I, NormalMeanReading F e σ (P a) O (read a)) {z : X} (hz : z ∈ O) (u v : X)
    (hasym : (LinearMap.range (fderiv ℝ (F ∘ (e.symm : X → M)) z).toLinearMap)ᗮ.starProjection
      (fderiv ℝ (fderiv ℝ (F ∘ (e.symm : X → M))) z u v) = 0) :
    ∑ a ∈ I, read a u v z = 0 :=
  Finset.sum_eq_zero fun a ha ↦ normalMeanReading_vanishes_on_asymptotic (h a ha) hz u v hasym

/-- Scale a `QuarticComponentJet` by any real constant `c`. -/
def QuarticComponentJet.scale {f : X → ℝ} {z : X} {k : ℕ} {δ fee : ℝ}
    (c : ℝ) (p : QuarticComponentJet f z k δ fee) :
    QuarticComponentJet (fun y ↦ c * f y) z k δ (|c| * fee) where
  window := p.window
  isOpen := p.isOpen
  mem := p.mem
  reg := p.reg.const_smul c
  bound := by
    have hreg : ContDiffAt ℝ k f z :=
      (contDiffWithinAt_iff_contDiffAt (p.isOpen.mem_nhds p.mem)).mp p.reg
    rw [iteratedFDerivWithin_of_isOpen k p.isOpen p.mem]
    change δ ^ k * ‖iteratedFDeriv ℝ k (c • f) z‖ ≤ |c| * fee
    rw [iteratedFDeriv_const_smul_apply hreg, norm_smul, Real.norm_eq_abs]
    have hbd := p.bound
    rw [iteratedFDerivWithin_of_isOpen k p.isOpen p.mem] at hbd
    calc
      δ ^ k * (|c| * ‖iteratedFDeriv ℝ k f z‖) = |c| * (δ ^ k * ‖iteratedFDeriv ℝ k f z‖) := by ring
      _ ≤ |c| * fee := mul_le_mul_of_nonneg_left hbd (abs_nonneg c)

/-- Add two `QuarticComponentJet`s at the same point, order, and width. -/
def QuarticComponentJet.add {f₁ f₂ : X → ℝ} {z : X} {k : ℕ} {δ fee₁ fee₂ : ℝ} (hδ : 0 ≤ δ)
    (p₁ : QuarticComponentJet f₁ z k δ fee₁) (p₂ : QuarticComponentJet f₂ z k δ fee₂) :
    QuarticComponentJet (fun y ↦ f₁ y + f₂ y) z k δ (fee₁ + fee₂) where
  window := p₁.window ∩ p₂.window
  isOpen := p₁.isOpen.inter p₂.isOpen
  mem := ⟨p₁.mem, p₂.mem⟩
  reg := (p₁.reg.mono Set.inter_subset_left).add (p₂.reg.mono Set.inter_subset_right)
  bound := by
    have hreg₁ : ContDiffAt ℝ k f₁ z :=
      (contDiffWithinAt_iff_contDiffAt (p₁.isOpen.mem_nhds p₁.mem)).mp p₁.reg
    have hreg₂ : ContDiffAt ℝ k f₂ z :=
      (contDiffWithinAt_iff_contDiffAt (p₂.isOpen.mem_nhds p₂.mem)).mp p₂.reg
    rw [iteratedFDerivWithin_of_isOpen k (p₁.isOpen.inter p₂.isOpen) ⟨p₁.mem, p₂.mem⟩]
    change δ ^ k * ‖iteratedFDeriv ℝ k (f₁ + f₂) z‖ ≤ fee₁ + fee₂
    rw [iteratedFDeriv_add_apply hreg₁ hreg₂]
    have hb₁ := p₁.bound
    have hb₂ := p₂.bound
    rw [iteratedFDerivWithin_of_isOpen k p₁.isOpen p₁.mem] at hb₁
    rw [iteratedFDerivWithin_of_isOpen k p₂.isOpen p₂.mem] at hb₂
    calc
      δ ^ k * ‖iteratedFDeriv ℝ k f₁ z + iteratedFDeriv ℝ k f₂ z‖
          ≤ δ ^ k * (‖iteratedFDeriv ℝ k f₁ z‖ + ‖iteratedFDeriv ℝ k f₂ z‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ k)
      _ = δ ^ k * ‖iteratedFDeriv ℝ k f₁ z‖ + δ ^ k * ‖iteratedFDeriv ℝ k f₂ z‖ := mul_add _ _ _
      _ ≤ fee₁ + fee₂ := add_le_add hb₁ hb₂

/-- Rewrite the scalar function in a `QuarticComponentJet` along a pointwise equality. -/
def QuarticComponentJet.congr {f₁ f₂ : X → ℝ} {z : X} {k : ℕ} {δ fee : ℝ}
    (h : ∀ y, f₁ y = f₂ y) (p : QuarticComponentJet f₁ z k δ fee) :
    QuarticComponentJet f₂ z k δ fee := by
  have heq : f₁ = f₂ := funext h
  subst heq
  exact p

/-- Enlarge the fee of a `QuarticComponentJet`. -/
def QuarticComponentJet.enlarge {f : X → ℝ} {z : X} {k : ℕ} {δ fee fee' : ℝ}
    (hle : fee ≤ fee') (p : QuarticComponentJet f z k δ fee) :
    QuarticComponentJet f z k δ fee' :=
  { p with bound := p.bound.trans hle }

private theorem meanObservationPrice_const_smul_le {f : X → Y} {O : Set X} {z : X} {m : ℕ}
    {δ : ℝ} (openO : IsOpen O) (hz : z ∈ O) (hf : ContDiffOn ℝ ∞ f O) (c : ℝ) :
    meanObservationPrice (c • f) z m δ ≤ |c| * meanObservationPrice f z m δ := by
  unfold meanObservationPrice
  have hval : ‖(c • f) z‖ = |c| * ‖f z‖ := by
    change ‖c • f z‖ = |c| * ‖f z‖
    rw [norm_smul, Real.norm_eq_abs]
  have hfd : fderiv ℝ (c • f) =ᶠ[𝓝 z] c • fderiv ℝ f := by
    filter_upwards [openO.mem_nhds hz] with y hy
    have hdiff : DifferentiableAt ℝ f y :=
      (hf.contDiffAt (openO.mem_nhds hy)).differentiableAt (by simp)
    exact fderiv_const_smul hdiff c
  have hfdsmooth : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
    (hf.contDiffAt (openO.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
  have hsum : (∑ j : Fin (m + 3), δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ (c • f)) z‖) =
      |c| * ∑ j : Fin (m + 3), δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hfd.iteratedFDeriv ℝ j.val).eq_of_nhds,
      iteratedFDeriv_const_smul_apply (hfdsmooth.of_le (by simp)),
      norm_smul, Real.norm_eq_abs]
    ring
  rw [hval, hsum, mul_max_of_nonneg _ _ (abs_nonneg c)]

private theorem meanObservationPrice_add_le {f g : X → Y} {O : Set X} {z : X} {m : ℕ}
    {δ : ℝ} (openO : IsOpen O) (hz : z ∈ O) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O)
    (hδ : 0 ≤ δ) :
    meanObservationPrice (f + g) z m δ ≤
      meanObservationPrice f z m δ + meanObservationPrice g z m δ := by
  unfold meanObservationPrice
  have hfd : fderiv ℝ (f + g) =ᶠ[𝓝 z] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [openO.mem_nhds hz] with y hy
    have h1 : DifferentiableAt ℝ f y :=
      (hf.contDiffAt (openO.mem_nhds hy)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ g y :=
      (hg.contDiffAt (openO.mem_nhds hy)).differentiableAt (by simp)
    exact fderiv_add h1 h2
  have hsm (u : X → Y) (hu : ContDiffOn ℝ ∞ u O) : ContDiffAt ℝ ∞ (fderiv ℝ u) z :=
    (hu.contDiffAt (openO.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
  have hfs := hsm f hf
  have hgs := hsm g hg
  have hsum : (∑ j : Fin (m + 3), δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ (f + g)) z‖) ≤
      (∑ j : Fin (m + 3), δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖) +
      (∑ j : Fin (m + 3), δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ g) z‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [(hfd.iteratedFDeriv ℝ j.val).eq_of_nhds,
      iteratedFDeriv_add_apply (hfs.of_le (by simp)) (hgs.of_le (by simp))]
    calc
      δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z + iteratedFDeriv ℝ j.val (fderiv ℝ g) z‖
          ≤ δ ^ j.val * (‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖ +
              ‖iteratedFDeriv ℝ j.val (fderiv ℝ g) z‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ _)
      _ = δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖ +
            δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ g) z‖ := mul_add _ _ _
  refine max_le ?_ ?_
  · exact (norm_add_le (f z) (g z)).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact hsum.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Concatenate two finite families of `QuarticMeanField`s into a single `Fin`-indexed family. -/
def concatMeanFields {N₁ N₂ : ℕ} (P₁ : Fin N₁ → QuarticMeanField n M)
    (P₂ : Fin N₂ → QuarticMeanField n M) :
    Fin (Fintype.card (Fin N₁ ⊕ Fin N₂)) → QuarticMeanField n M :=
  fun j ↦ match (Fintype.equivFin (Fin N₁ ⊕ Fin N₂)).symm j with
    | .inl a => P₁ a
    | .inr b => P₂ b

theorem finiteNormalMean_concat_field {N₁ N₂ : ℕ} (P₁ : Fin N₁ → QuarticMeanField n M)
    (P₂ : Fin N₂ → QuarticMeanField n M) :
    (finiteNormalMean Finset.univ (concatMeanFields P₁ P₂)).field =
      (finiteNormalMean Finset.univ P₁).field + (finiteNormalMean Finset.univ P₂).field := by
  let J := Fin N₁ ⊕ Fin N₂
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let g : J → M → Y := fun s ↦ match s with
    | .inl a => (P₁ a).field
    | .inr b => (P₂ b).field
  have hfield (j : Fin (Fintype.card J)) : (concatMeanFields P₁ P₂ j).field = g (e.symm j) := by
    dsimp only [concatMeanFields, g]
    cases e.symm j <;> rfl
  change ∑ j : Fin (Fintype.card J), (concatMeanFields P₁ P₂ j).field =
    (∑ a, (P₁ a).field) + (∑ b, (P₂ b).field)
  simp_rw [hfield]
  rw [Equiv.sum_comp e.symm g, Fintype.sum_sum_type]

theorem finiteNormalMean_scale_field {N : ℕ} (c : ℝ) (P : Fin N → QuarticMeanField n M) :
    (finiteNormalMean Finset.univ (fun a ↦ scaleMeanField c (P a))).field =
      c • (finiteNormalMean Finset.univ P).field := by
  change (∑ a : Fin N, c • (P a).field) = c • (∑ a : Fin N, (P a).field)
  rw [← Finset.smul_sum]

end NormalMeanAlgebra

/-! ### Section 2: Exact polynomial decomposition of `formalMean` and `BaseMeanPacket` linear lifts -/

section DisplacedFormalMean

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))
local notation "Row" => κ →₀ ℤ
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Zero-frequency resonant Gram coefficient between two weights `P` and `Q` in chart `b`. -/
def pairGramMean (L : Site) (P Q : Weight) (b : «ι») (u v z : X) : ℝ :=
  formalTrigMean (physicalGramCoefficients (P.carriers (L.phase b) (L.wavelength b))
    (Q.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v)

/-- Pure finite-dimensional bilinear slot kernel for `formalTrigMean (physicalGramCoefficients ...)`. -/
private def gramSlotKernel (ℓ₁ ℓ₂ : Row) (p₁ p₂ : Y × Y) : ℝ :=
  (if ℓ₁ = ℓ₂ then (inner ℝ p₁.1 p₂.1 + inner ℝ p₁.2 p₂.2) / 2 else 0) +
  (if ℓ₁ + ℓ₂ = 0 then (inner ℝ p₁.1 p₂.1 - inner ℝ p₁.2 p₂.2) / 2 else 0)

private theorem gramSlotKernel_add_left (ℓ₁ ℓ₂ : Row) (a b p₂ : Y × Y) :
    gramSlotKernel ℓ₁ ℓ₂ (a.1 + b.1, a.2 + b.2) p₂ =
      gramSlotKernel ℓ₁ ℓ₂ a p₂ + gramSlotKernel ℓ₁ ℓ₂ b p₂ := by
  unfold gramSlotKernel
  split_ifs <;> first | (simp only [inner_add_left]; ring) | ring

private theorem gramSlotKernel_smul_left (ℓ₁ ℓ₂ : Row) (c : ℝ) (a p₂ : Y × Y) :
    gramSlotKernel ℓ₁ ℓ₂ (c • a.1, c • a.2) p₂ = c * gramSlotKernel ℓ₁ ℓ₂ a p₂ := by
  unfold gramSlotKernel
  split_ifs <;> first | (simp only [real_inner_smul_left]; ring) | ring

private theorem gramSlotKernel_comm (ℓ₁ ℓ₂ : Row) (p₁ p₂ : Y × Y) :
    gramSlotKernel ℓ₁ ℓ₂ p₁ p₂ = gramSlotKernel ℓ₂ ℓ₁ p₂ p₁ := by
  unfold gramSlotKernel
  simp only [real_inner_comm p₁.1 p₂.1, real_inner_comm p₁.2 p₂.2, eq_comm (a := ℓ₁) (b := ℓ₂),
    add_comm ℓ₁ ℓ₂]

private theorem pairGramMean_eq_sum (L : Site) (P Q : Weight) (b : «ι») (u v z : X) :
    let kP := P.carriers (L.phase b) (L.wavelength b)
    let kQ := Q.carriers (L.phase b) (L.wavelength b)
    let x := realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label (L.phase b) (L.wavelength b))
      (L.chart b) z u
    let y := realVelocityCoefficients (WeightCarrierTable.integer Q.weight Q.label (L.phase b) (L.wavelength b))
      (L.chart b) z v
    pairGramMean L P Q b u v z =
      ∑ i : Option (Fin P.weight.count), ∑ j : Option (Fin Q.weight.count),
        gramSlotKernel (kP.slotLabel i) (kQ.slotLabel j) (x i) (y j) := by
  classical
  intro kP kQ x y
  unfold pairGramMean
  have eq := physicalGramCoefficients_mean kP kQ (L.chart b) z u v
  simp only [formalTrigMean, Fintype.sum_sum_type, jointVelocityLabels, jointLeftVelocity,
    jointRightVelocity, Sum.elim_inl, Sum.elim_inr, Prod.fst_zero, Prod.snd_zero,
    inner_zero_left, inner_zero_right, add_zero, zero_add, sub_zero, zero_div, ite_self,
    Finset.sum_const_zero] at eq
  change (physicalGramCoefficients kP kQ (L.chart b) z u v).1 0 = _
  rw [eq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  unfold gramSlotKernel
  dsimp only [x, y]
  rfl

theorem pairGramMean_comm (L : Site) (P Q : Weight) (b : «ι») (u v z : X) :
    pairGramMean L P Q b u v z = pairGramMean L Q P b v u z :=
  physicalGram_zero_transpose (P.carriers (L.phase b) (L.wavelength b))
    (Q.carriers (L.phase b) (L.wavelength b)) (L.chart b) z u v

/-- Pure finite-dimensional nonnegativity of the zero-frequency resonant self-Gram sum. -/
private theorem gramSelfZero_nonneg {idx : Type*} [Fintype idx] (lab : idx → Row) (x : idx → Y × Y) :
    0 ≤ ∑ i : idx, ∑ j : idx, gramSlotKernel (lab i) (lab j) (x i) (x j) := by
  classical
  let S : Finset Row := Finset.univ.image lab ∪ Finset.univ.image (fun i ↦ -lab i)
  have hmem (i : idx) : lab i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem lab (Finset.mem_univ i))
  have hneg (ℓ : Row) (hℓ : ℓ ∈ S) : -ℓ ∈ S := by
    rcases Finset.mem_union.mp hℓ with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      rw [neg_neg]
      exact hmem i
  let A (ℓ : Row) : Y := ∑ i with lab i = ℓ, (x i).1
  let B (ℓ : Row) : Y := ∑ i with lab i = ℓ, (x i).2
  have hdiag (f : idx → Y) :
      (∑ i : idx, ∑ j : idx, if lab i = lab j then inner ℝ (f i) (f j) else 0) =
        ∑ ℓ ∈ S, inner ℝ (∑ i with lab i = ℓ, f i) (∑ j with lab j = ℓ, f j) := by
    have hrhs (ℓ : Row) :
        inner ℝ (∑ i with lab i = ℓ, f i) (∑ j with lab j = ℓ, f j) =
          ∑ i : idx, ∑ j : idx, if lab i = ℓ ∧ lab j = ℓ then inner ℝ (f i) (f j) else 0 := by
      rw [sum_inner]
      simp_rw [inner_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : lab i = ℓ <;> simp [hi]
    symm
    simp_rw [hrhs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : lab i = lab j
    · rw [Finset.sum_eq_single (lab i)]
      · simp [hij]
      · intro ℓ _ hne
        simp [Ne.symm hne]
      · intro hnot; exact (hnot (hmem i)).elim
    · simp only [hij, ↓reduceIte]
      exact Finset.sum_eq_zero fun ℓ _ ↦ by
        have hnot : ¬ (lab i = ℓ ∧ lab j = ℓ) := fun h ↦ hij (h.1.trans h.2.symm)
        simp [hnot]
  have hanti (f : idx → Y) :
      (∑ i : idx, ∑ j : idx, if lab i + lab j = 0 then inner ℝ (f i) (f j) else 0) =
        ∑ ℓ ∈ S, inner ℝ (∑ i with lab i = ℓ, f i) (∑ j with lab j = -ℓ, f j) := by
    have hrhs (ℓ : Row) :
        inner ℝ (∑ i with lab i = ℓ, f i) (∑ j with lab j = -ℓ, f j) =
          ∑ i : idx, ∑ j : idx, if lab i = ℓ ∧ lab j = -ℓ then inner ℝ (f i) (f j) else 0 := by
      rw [sum_inner]
      simp_rw [inner_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : lab i = ℓ <;> simp [hi]
    symm
    simp_rw [hrhs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : lab i + lab j = 0
    · have hj : lab j = -lab i := eq_neg_of_add_eq_zero_right hij
      rw [Finset.sum_eq_single (lab i)]
      · rw [hj]; simp
      · intro ℓ _ hne
        simp [Ne.symm hne]
      · intro hnot; exact (hnot (hmem i)).elim
    · simp only [hij, ↓reduceIte]
      exact Finset.sum_eq_zero fun ℓ _ ↦ by
        have hnot : ¬ (lab i = ℓ ∧ lab j = -ℓ) := fun h ↦ hij (by rw [h.1, h.2, add_neg_cancel])
        simp [hnot]
  have hsplit : (∑ i : idx, ∑ j : idx, gramSlotKernel (lab i) (lab j) (x i) (x j)) =
      ((∑ ℓ ∈ S, (inner ℝ (A ℓ) (A ℓ) + inner ℝ (A ℓ) (A (-ℓ)))) +
       (∑ ℓ ∈ S, (inner ℝ (B ℓ) (B ℓ) - inner ℝ (B ℓ) (B (-ℓ))))) / 2 := by
    have h1 : ∀ i j : idx, gramSlotKernel (lab i) (lab j) (x i) (x j) =
        ((if lab i = lab j then inner ℝ (x i).1 (x j).1 else 0) +
         (if lab i + lab j = 0 then inner ℝ (x i).1 (x j).1 else 0) +
         ((if lab i = lab j then inner ℝ (x i).2 (x j).2 else 0) -
          (if lab i + lab j = 0 then inner ℝ (x i).2 (x j).2 else 0))) / 2 := by
      intro i j
      unfold gramSlotKernel
      split_ifs <;> ring
    simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hdiag (fun i ↦ (x i).1), hanti (fun i ↦ (x i).1),
      hdiag (fun i ↦ (x i).2), hanti (fun i ↦ (x i).2)]
  have hneg_sum (g : Row → ℝ) : ∑ ℓ ∈ S, g (-ℓ) = ∑ ℓ ∈ S, g ℓ :=
    Finset.sum_bij (fun ℓ _ ↦ -ℓ) (fun ℓ hℓ ↦ hneg ℓ hℓ)
      (fun _ _ _ _ h ↦ neg_injective h)
      (fun ℓ hℓ ↦ ⟨-ℓ, hneg ℓ hℓ, neg_neg ℓ⟩) (fun _ _ ↦ rfl)
  have hA : 0 ≤ ∑ ℓ ∈ S, (inner ℝ (A ℓ) (A ℓ) + inner ℝ (A ℓ) (A (-ℓ))) := by
    have htwice : 2 * ∑ ℓ ∈ S, (inner ℝ (A ℓ) (A ℓ) + inner ℝ (A ℓ) (A (-ℓ))) =
        ∑ ℓ ∈ S, ‖A ℓ + A (-ℓ)‖ ^ 2 := by
      have hsym : ∑ ℓ ∈ S, inner ℝ (A (-ℓ)) (A (-ℓ)) = ∑ ℓ ∈ S, inner ℝ (A ℓ) (A ℓ) :=
        hneg_sum (fun ℓ ↦ inner ℝ (A ℓ) (A ℓ))
      have hexp (ℓ : Row) : ‖A ℓ + A (-ℓ)‖ ^ 2 =
          inner ℝ (A ℓ) (A ℓ) + inner ℝ (A (-ℓ)) (A (-ℓ)) + 2 * inner ℝ (A ℓ) (A (-ℓ)) := by
        rw [← real_inner_self_eq_norm_sq (A ℓ + A (-ℓ)),
          inner_add_left, inner_add_right, inner_add_right, real_inner_comm (A (-ℓ)) (A ℓ)]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, hsym, ← Finset.mul_sum]
      ring
    have hnn : 0 ≤ ∑ ℓ ∈ S, ‖A ℓ + A (-ℓ)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith only [htwice, hnn]
  have hB : 0 ≤ ∑ ℓ ∈ S, (inner ℝ (B ℓ) (B ℓ) - inner ℝ (B ℓ) (B (-ℓ))) := by
    have htwice : 2 * ∑ ℓ ∈ S, (inner ℝ (B ℓ) (B ℓ) - inner ℝ (B ℓ) (B (-ℓ))) =
        ∑ ℓ ∈ S, ‖B ℓ - B (-ℓ)‖ ^ 2 := by
      have hsym : ∑ ℓ ∈ S, inner ℝ (B (-ℓ)) (B (-ℓ)) = ∑ ℓ ∈ S, inner ℝ (B ℓ) (B ℓ) :=
        hneg_sum (fun ℓ ↦ inner ℝ (B ℓ) (B ℓ))
      have hexp (ℓ : Row) : ‖B ℓ - B (-ℓ)‖ ^ 2 =
          inner ℝ (B ℓ) (B ℓ) + inner ℝ (B (-ℓ)) (B (-ℓ)) - 2 * inner ℝ (B ℓ) (B (-ℓ)) := by
        rw [← real_inner_self_eq_norm_sq (B ℓ - B (-ℓ)),
          inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (B (-ℓ)) (B ℓ)]
        ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsym, ← Finset.mul_sum]
      ring
    have hnn : 0 ≤ ∑ ℓ ∈ S, ‖B ℓ - B (-ℓ)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith only [htwice, hnn]
  rw [hsplit]
  linarith only [hA, hB]

/-- Every weight `W` has a positive semidefinite zero-frequency resonant self-Gram:
`0 ≤ pairGramMean L W W b u u z` unconditionally. -/
theorem pairGramMean_self_nonneg (L : Site) (W : Weight) (b : «ι») (u z : X) :
    0 ≤ pairGramMean L W W b u u z := by
  rw [pairGramMean_eq_sum]
  exact gramSelfZero_nonneg _ _

omit [IsManifold IM ∞ M] in
private theorem actualVelocity_const_smul_grid (f : M → Y) (c : ℝ) (p : M) :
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
      exact (hd.hasMFDerivAt.const_smul c).mfderiv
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
private theorem realVel_zero_slot_eq {W : Weight} (φ : κ → X → ℝ) («λ₀» : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u : X) :
    let T := WeightCarrierTable.integer W.weight W.label φ «λ₀»
    realVelocityCoefficients T e z u none =
      ((actualVelocity (I := IM) W.weight.mean (e.symm z)) (inverseChartTangent e z u), 0) := by
  intro T
  have hzero : (actualVelocity (I := IM) (0 : M → Y) (e.symm z)) (inverseChartTangent e z u) = 0 := by
    have h0 : (0 : M → Y) = fun _ : M ↦ (0 : Y) := rfl
    unfold actualVelocity
    rw [h0, mfderiv_const, ContinuousLinearMap.comp_zero]
    rfl
  refine Prod.ext ?_ ?_ <;>
    (ext k; simp only [realVelocityCoefficients, weightFourierVelocity, weightPhaseSlot,
      weightRealSlot, weightImagSlot, demodulatedVelocity, weightChartVelocity, hzero,
      PiLp.zero_apply, WithLp.ofLp_toLp, Complex.ofReal_zero, mul_zero, add_zero, inv_one,
      one_mul, Complex.ofReal_re, Complex.ofReal_im, neg_zero])

omit [DecidableEq κ] in
private theorem realVel_scaled_slot_eq {W' W : Weight} (φ : κ → X → ℝ) («λ₀» : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u : X) (a : Fin W.weight.count) (a' : Fin W'.weight.count)
    (c : ℝ)
    (hr : W.weight.realField a = c • W'.weight.realField a')
    (hi : W.weight.imagField a = c • W'.weight.imagField a')
    (hl : W.label a = W'.label a') :
    let TW := WeightCarrierTable.integer W.weight W.label φ «λ₀»
    let TW' := WeightCarrierTable.integer W'.weight W'.label φ «λ₀»
    realVelocityCoefficients TW e z u (some a) =
      (c • (realVelocityCoefficients TW' e z u (some a')).1,
       c • (realVelocityCoefficients TW' e z u (some a')).2) := by
  intro TW TW'
  have hph : TW.phase a z = TW'.phase a' z := by
    simp only [TW, TW', WeightCarrierTable.integer, hl]
  have hre : weightChartVelocity e (W.weight.realField a) z u =
      c • weightChartVelocity e (W'.weight.realField a') z u := by
    simp only [weightChartVelocity, hr, actualVelocity_const_smul_grid, smul_apply]
  have him : weightChartVelocity e (W.weight.imagField a) z u =
      c • weightChartVelocity e (W'.weight.imagField a') z u := by
    simp only [weightChartVelocity, hi, actualVelocity_const_smul_grid, smul_apply]
  have hL (k : Fin (criticalDim n)) :
      weightFourierVelocity W.weight TW.phase e (some a) z u k =
        (c : ℂ) * weightFourierVelocity W'.weight TW'.phase e (some a') z u k := by
    simp only [weightFourierVelocity, weightPhaseSlot, weightRealSlot, weightImagSlot,
      demodulatedVelocity, hph, hre, him, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  refine Prod.ext ?_ ?_
  · ext k
    simp only [realVelocityCoefficients, hL, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · ext k
    simp only [realVelocityCoefficients, hL, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring

/-- Exact left linearity of `pairGramMean` on `displacedPair U B y`. -/
theorem pairGramMean_displacedPair_left (L : Site) (U B Q : Weight) (y : ℝ) (b : «ι») (u v z : X) :
    pairGramMean L (displacedPair U B y) Q b u v z =
      pairGramMean L U Q b u v z + y * pairGramMean L B Q b u v z := by
  let W := displacedPair U B y
  let kW := W.carriers (L.phase b) (L.wavelength b)
  let kU := U.carriers (L.phase b) (L.wavelength b)
  let kB := B.carriers (L.phase b) (L.wavelength b)
  let kQ := Q.carriers (L.phase b) (L.wavelength b)
  let TW := WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b)
  let TU := WeightCarrierTable.integer U.weight U.label (L.phase b) (L.wavelength b)
  let TB := WeightCarrierTable.integer B.weight B.label (L.phase b) (L.wavelength b)
  let TQ := WeightCarrierTable.integer Q.weight Q.label (L.phase b) (L.wavelength b)
  let xW := realVelocityCoefficients TW (L.chart b) z u
  let xU := realVelocityCoefficients TU (L.chart b) z u
  let xB := realVelocityCoefficients TB (L.chart b) z u
  let yQ := realVelocityCoefficients TQ (L.chart b) z v
  rw [pairGramMean_eq_sum L W Q, pairGramMean_eq_sum L U Q, pairGramMean_eq_sum L B Q]
  have hW : (∑ i : Option (Fin W.weight.count), ∑ j : Option (Fin Q.weight.count),
      gramSlotKernel (kW.slotLabel i) (kQ.slotLabel j) (xW i) (yQ j)) =
      ∑ j : Option (Fin Q.weight.count), ∑ i : Option (Fin W.weight.count),
        gramSlotKernel (kW.slotLabel i) (kQ.slotLabel j) (xW i) (yQ j) := Finset.sum_comm
  have hU : (∑ i : Option (Fin U.weight.count), ∑ j : Option (Fin Q.weight.count),
      gramSlotKernel (kU.slotLabel i) (kQ.slotLabel j) (xU i) (yQ j)) =
      ∑ j : Option (Fin Q.weight.count), ∑ i : Option (Fin U.weight.count),
        gramSlotKernel (kU.slotLabel i) (kQ.slotLabel j) (xU i) (yQ j) := Finset.sum_comm
  have hB : (∑ i : Option (Fin B.weight.count), ∑ j : Option (Fin Q.weight.count),
      gramSlotKernel (kB.slotLabel i) (kQ.slotLabel j) (xB i) (yQ j)) =
      ∑ j : Option (Fin Q.weight.count), ∑ i : Option (Fin B.weight.count),
        gramSlotKernel (kB.slotLabel i) (kQ.slotLabel j) (xB i) (yQ j) := Finset.sum_comm
  change (∑ i, ∑ j, gramSlotKernel (kW.slotLabel i) (kQ.slotLabel j) (xW i) (yQ j)) =
    (∑ i, ∑ j, gramSlotKernel (kU.slotLabel i) (kQ.slotLabel j) (xU i) (yQ j)) +
    y * (∑ i, ∑ j, gramSlotKernel (kB.slotLabel i) (kQ.slotLabel j) (xB i) (yQ j))
  rw [hW, hU, hB, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
  have hmean : xW none = ((xU none).1 + y • (xB none).1, (xU none).2 + y • (xB none).2) := by
    have hm : actualVelocity (I := IM) (U.weight.mean + y • B.weight.mean) (L.chart b |>.symm z) =
        actualVelocity (I := IM) U.weight.mean ((L.chart b).symm z) +
        y • actualVelocity (I := IM) B.weight.mean ((L.chart b).symm z) := by
      unfold actualVelocity
      rw [ambientDerivative_add _ _ U.weight.meanSmooth (contMDiff_const_rescale _ B.weight.meanSmooth y),
        ambientDerivative_const_rescale _ B.weight.meanSmooth]
    dsimp only [xW, xU, xB]
    rw [realVel_zero_slot_eq, realVel_zero_slot_eq, realVel_zero_slot_eq]
    change (actualVelocity (I := IM) (U.weight.mean + y • B.weight.mean) ((L.chart b).symm z)
        (inverseChartTangent (L.chart b) z u), (0 : Y)) = _
    rw [hm, add_apply, smul_apply, smul_zero, add_zero]
  have h0 : gramSlotKernel (kW.slotLabel none) (kQ.slotLabel j) (xW none) (yQ j) =
      gramSlotKernel (kU.slotLabel none) (kQ.slotLabel j) (xU none) (yQ j) +
      y * gramSlotKernel (kB.slotLabel none) (kQ.slotLabel j) (xB none) (yQ j) := by
    have hlW : kW.slotLabel none = 0 := rfl
    have hlU : kU.slotLabel none = 0 := rfl
    have hlB : kB.slotLabel none = 0 := rfl
    rw [hlW, hlU, hlB, hmean,
      gramSlotKernel_add_left 0 (kQ.slotLabel j) (xU none) (y • (xB none).1, y • (xB none).2),
      gramSlotKernel_smul_left]
  let J := Fin U.weight.count ⊕ Fin B.weight.count
  let eqJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  have hmodes : (∑ i : Fin W.weight.count,
      gramSlotKernel (kW.slotLabel (some i)) (kQ.slotLabel j) (xW (some i)) (yQ j)) =
      (∑ a : Fin U.weight.count,
        gramSlotKernel (kU.slotLabel (some a)) (kQ.slotLabel j) (xU (some a)) (yQ j)) +
      y * (∑ d : Fin B.weight.count,
        gramSlotKernel (kB.slotLabel (some d)) (kQ.slotLabel j) (xB (some d)) (yQ j)) := by
    let g : J → ℝ := fun s ↦ match s with
      | .inl a => gramSlotKernel (kU.slotLabel (some a)) (kQ.slotLabel j) (xU (some a)) (yQ j)
      | .inr d => y * gramSlotKernel (kB.slotLabel (some d)) (kQ.slotLabel j) (xB (some d)) (yQ j)
    have hmatch (i : Fin W.weight.count) :
        gramSlotKernel (kW.slotLabel (some i)) (kQ.slotLabel j) (xW (some i)) (yQ j) = g (eqJ.symm i) := by
      generalize hs : eqJ.symm i = s
      have hs' : (Fintype.equivFin (Fin U.weight.count ⊕ Fin B.weight.count)).symm i = s := hs
      cases s with
      | inl a =>
        have hvel := realVel_scaled_slot_eq (W' := U) (W := W) (L.phase b) (L.wavelength b) (L.chart b) z u i a 1
          (by simp only [W, displacedPair, hs', one_smul])
          (by simp only [W, displacedPair, hs', one_smul])
          (by simp only [W, displacedPair, hs'])
        have hlab : kW.slotLabel (some i) = kU.slotLabel (some a) := by
          simp only [kW, kU, MixedPhysicalWeight.carriers, LiftedWeightCarriers.slotLabel,
            LiftedWeightCarriers.integer, W, displacedPair, hs']
        dsimp only [xW, xU, g]
        rw [hlab, hvel, one_smul, one_smul]
      | inr d =>
        have hvel := realVel_scaled_slot_eq (W' := B) (W := W) (L.phase b) (L.wavelength b) (L.chart b) z u i d y
          (by simp only [W, displacedPair, hs'])
          (by simp only [W, displacedPair, hs'])
          (by simp only [W, displacedPair, hs'])
        have hlab : kW.slotLabel (some i) = kB.slotLabel (some d) := by
          simp only [kW, kB, MixedPhysicalWeight.carriers, LiftedWeightCarriers.slotLabel,
            LiftedWeightCarriers.integer, W, displacedPair, hs']
        dsimp only [xW, xB, g]
        rw [hlab, hvel, gramSlotKernel_smul_left]
    rw [Finset.sum_congr rfl fun i _ ↦ hmatch i]
    change ∑ i : Fin (Fintype.card J), g (eqJ.symm i) = _
    rw [Equiv.sum_comp eqJ.symm g, Fintype.sum_sum_type]
    simp only [g, ← Finset.mul_sum]
  rw [h0, hmodes]
  ring

theorem pairGramMean_displacedPair_right (L : Site) (P U B : Weight) (y : ℝ) (b : «ι») (u v z : X) :
    pairGramMean L P (displacedPair U B y) b u v z =
      pairGramMean L P U b u v z + y * pairGramMean L P B b u v z := by
  rw [pairGramMean_comm, pairGramMean_displacedPair_left, pairGramMean_comm L U P,
    pairGramMean_comm L B P]

/-- Exact left linearity of `pairGramMean` on `displacedModes U B C x y`. -/
theorem pairGramMean_displacedModes_left (L : Site) (U B C Q : Weight) (x y : ℝ)
    (b : «ι») (u v z : X) :
    pairGramMean L (displacedModes U B C x y) Q b u v z =
      pairGramMean L U Q b u v z + x * pairGramMean L C Q b u v z +
      y * pairGramMean L B Q b u v z := by
  let W := displacedModes U B C x y
  let kW := W.carriers (L.phase b) (L.wavelength b)
  let kU := U.carriers (L.phase b) (L.wavelength b)
  let kB := B.carriers (L.phase b) (L.wavelength b)
  let kC := C.carriers (L.phase b) (L.wavelength b)
  let kQ := Q.carriers (L.phase b) (L.wavelength b)
  let TW := WeightCarrierTable.integer W.weight W.label (L.phase b) (L.wavelength b)
  let TU := WeightCarrierTable.integer U.weight U.label (L.phase b) (L.wavelength b)
  let TB := WeightCarrierTable.integer B.weight B.label (L.phase b) (L.wavelength b)
  let TC := WeightCarrierTable.integer C.weight C.label (L.phase b) (L.wavelength b)
  let TQ := WeightCarrierTable.integer Q.weight Q.label (L.phase b) (L.wavelength b)
  let xW := realVelocityCoefficients TW (L.chart b) z u
  let xU := realVelocityCoefficients TU (L.chart b) z u
  let xB := realVelocityCoefficients TB (L.chart b) z u
  let xC := realVelocityCoefficients TC (L.chart b) z u
  let yQ := realVelocityCoefficients TQ (L.chart b) z v
  rw [pairGramMean_eq_sum L W Q, pairGramMean_eq_sum L U Q, pairGramMean_eq_sum L C Q,
    pairGramMean_eq_sum L B Q]
  have hW : (∑ i : Option (Fin W.weight.count), ∑ j : Option (Fin Q.weight.count),
      gramSlotKernel (kW.slotLabel i) (kQ.slotLabel j) (xW i) (yQ j)) =
      ∑ j : Option (Fin Q.weight.count), ∑ i : Option (Fin W.weight.count),
        gramSlotKernel (kW.slotLabel i) (kQ.slotLabel j) (xW i) (yQ j) := Finset.sum_comm
  have hU : (∑ i : Option (Fin U.weight.count), ∑ j : Option (Fin Q.weight.count),
      gramSlotKernel (kU.slotLabel i) (kQ.slotLabel j) (xU i) (yQ j)) =
      ∑ j : Option (Fin Q.weight.count), ∑ i : Option (Fin U.weight.count),
        gramSlotKernel (kU.slotLabel i) (kQ.slotLabel j) (xU i) (yQ j) := Finset.sum_comm
  have hC : (∑ i : Option (Fin C.weight.count), ∑ j : Option (Fin Q.weight.count),
      gramSlotKernel (kC.slotLabel i) (kQ.slotLabel j) (xC i) (yQ j)) =
      ∑ j : Option (Fin Q.weight.count), ∑ i : Option (Fin C.weight.count),
        gramSlotKernel (kC.slotLabel i) (kQ.slotLabel j) (xC i) (yQ j) := Finset.sum_comm
  have hB : (∑ i : Option (Fin B.weight.count), ∑ j : Option (Fin Q.weight.count),
      gramSlotKernel (kB.slotLabel i) (kQ.slotLabel j) (xB i) (yQ j)) =
      ∑ j : Option (Fin Q.weight.count), ∑ i : Option (Fin B.weight.count),
        gramSlotKernel (kB.slotLabel i) (kQ.slotLabel j) (xB i) (yQ j) := Finset.sum_comm
  change (∑ i, ∑ j, gramSlotKernel (kW.slotLabel i) (kQ.slotLabel j) (xW i) (yQ j)) =
    (∑ i, ∑ j, gramSlotKernel (kU.slotLabel i) (kQ.slotLabel j) (xU i) (yQ j)) +
    x * (∑ i, ∑ j, gramSlotKernel (kC.slotLabel i) (kQ.slotLabel j) (xC i) (yQ j)) +
    y * (∑ i, ∑ j, gramSlotKernel (kB.slotLabel i) (kQ.slotLabel j) (xB i) (yQ j))
  rw [hW, hU, hC, hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
  have hmean : xW none = ((xU none).1 + x • (xC none).1 + y • (xB none).1,
      (xU none).2 + x • (xC none).2 + y • (xB none).2) := by
    have hm : actualVelocity (I := IM) (U.weight.mean + x • C.weight.mean + y • B.weight.mean)
        ((L.chart b).symm z) =
        actualVelocity (I := IM) U.weight.mean ((L.chart b).symm z) +
        x • actualVelocity (I := IM) C.weight.mean ((L.chart b).symm z) +
        y • actualVelocity (I := IM) B.weight.mean ((L.chart b).symm z) := by
      unfold actualVelocity
      have hC := contMDiff_const_rescale _ C.weight.meanSmooth x
      have hB := contMDiff_const_rescale _ B.weight.meanSmooth y
      rw [ambientDerivative_add _ _ (U.weight.meanSmooth.add hC) hB,
        ambientDerivative_add _ _ U.weight.meanSmooth hC,
        ambientDerivative_const_rescale _ C.weight.meanSmooth,
        ambientDerivative_const_rescale _ B.weight.meanSmooth]
    dsimp only [xW, xU, xC, xB]
    rw [realVel_zero_slot_eq, realVel_zero_slot_eq, realVel_zero_slot_eq, realVel_zero_slot_eq]
    change (actualVelocity (I := IM) (U.weight.mean + x • C.weight.mean + y • B.weight.mean)
        ((L.chart b).symm z) (inverseChartTangent (L.chart b) z u), (0 : Y)) = _
    rw [hm, add_apply, add_apply, smul_apply, smul_apply,
      smul_zero, smul_zero, add_zero, add_zero]
  have h0 : gramSlotKernel (kW.slotLabel none) (kQ.slotLabel j) (xW none) (yQ j) =
      gramSlotKernel (kU.slotLabel none) (kQ.slotLabel j) (xU none) (yQ j) +
      x * gramSlotKernel (kC.slotLabel none) (kQ.slotLabel j) (xC none) (yQ j) +
      y * gramSlotKernel (kB.slotLabel none) (kQ.slotLabel j) (xB none) (yQ j) := by
    have hlW : kW.slotLabel none = 0 := rfl
    have hlU : kU.slotLabel none = 0 := rfl
    have hlC : kC.slotLabel none = 0 := rfl
    have hlB : kB.slotLabel none = 0 := rfl
    rw [hlW, hlU, hlC, hlB, hmean,
      gramSlotKernel_add_left 0 (kQ.slotLabel j)
        ((xU none).1 + x • (xC none).1, (xU none).2 + x • (xC none).2)
        (y • (xB none).1, y • (xB none).2),
      gramSlotKernel_add_left 0 (kQ.slotLabel j) (xU none) (x • (xC none).1, x • (xC none).2),
      gramSlotKernel_smul_left, gramSlotKernel_smul_left]
  let J := Fin U.weight.count ⊕ Fin C.weight.count ⊕ Fin B.weight.count
  let eqJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  have hmodes : (∑ i : Fin W.weight.count,
      gramSlotKernel (kW.slotLabel (some i)) (kQ.slotLabel j) (xW (some i)) (yQ j)) =
      (∑ a : Fin U.weight.count,
        gramSlotKernel (kU.slotLabel (some a)) (kQ.slotLabel j) (xU (some a)) (yQ j)) +
      x * (∑ c : Fin C.weight.count,
        gramSlotKernel (kC.slotLabel (some c)) (kQ.slotLabel j) (xC (some c)) (yQ j)) +
      y * (∑ d : Fin B.weight.count,
        gramSlotKernel (kB.slotLabel (some d)) (kQ.slotLabel j) (xB (some d)) (yQ j)) := by
    let g : J → ℝ := fun s ↦ match s with
      | .inl a => gramSlotKernel (kU.slotLabel (some a)) (kQ.slotLabel j) (xU (some a)) (yQ j)
      | .inr (.inl c) => x * gramSlotKernel (kC.slotLabel (some c)) (kQ.slotLabel j) (xC (some c)) (yQ j)
      | .inr (.inr d) => y * gramSlotKernel (kB.slotLabel (some d)) (kQ.slotLabel j) (xB (some d)) (yQ j)
    have hmatch (i : Fin W.weight.count) :
        gramSlotKernel (kW.slotLabel (some i)) (kQ.slotLabel j) (xW (some i)) (yQ j) = g (eqJ.symm i) := by
      generalize hs : eqJ.symm i = s
      have hs' : (Fintype.equivFin (Fin U.weight.count ⊕ Fin C.weight.count ⊕ Fin B.weight.count)).symm i = s := hs
      rcases s with a | c | d
      · have hvel := realVel_scaled_slot_eq (W' := U) (W := W) (L.phase b) (L.wavelength b) (L.chart b) z u i a 1
          (by simp only [W, displacedModes, hs', one_smul])
          (by simp only [W, displacedModes, hs', one_smul])
          (by simp only [W, displacedModes, hs'])
        have hlab : kW.slotLabel (some i) = kU.slotLabel (some a) := by
          simp only [kW, kU, MixedPhysicalWeight.carriers, LiftedWeightCarriers.slotLabel,
            LiftedWeightCarriers.integer, W, displacedModes, hs']
        dsimp only [xW, xU, g]
        rw [hlab, hvel, one_smul, one_smul]
      · have hvel := realVel_scaled_slot_eq (W' := C) (W := W) (L.phase b) (L.wavelength b) (L.chart b) z u i c x
          (by simp only [W, displacedModes, hs'])
          (by simp only [W, displacedModes, hs'])
          (by simp only [W, displacedModes, hs'])
        have hlab : kW.slotLabel (some i) = kC.slotLabel (some c) := by
          simp only [kW, kC, MixedPhysicalWeight.carriers, LiftedWeightCarriers.slotLabel,
            LiftedWeightCarriers.integer, W, displacedModes, hs']
        dsimp only [xW, xC, g]
        rw [hlab, hvel, gramSlotKernel_smul_left]
      · have hvel := realVel_scaled_slot_eq (W' := B) (W := W) (L.phase b) (L.wavelength b) (L.chart b) z u i d y
          (by simp only [W, displacedModes, hs'])
          (by simp only [W, displacedModes, hs'])
          (by simp only [W, displacedModes, hs'])
        have hlab : kW.slotLabel (some i) = kB.slotLabel (some d) := by
          simp only [kW, kB, MixedPhysicalWeight.carriers, LiftedWeightCarriers.slotLabel,
            LiftedWeightCarriers.integer, W, displacedModes, hs']
        dsimp only [xW, xB, g]
        rw [hlab, hvel, gramSlotKernel_smul_left]
    rw [Finset.sum_congr rfl fun i _ ↦ hmatch i]
    change ∑ i : Fin (Fintype.card J), g (eqJ.symm i) = _
    rw [Equiv.sum_comp eqJ.symm g, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [g, ← Finset.mul_sum]
    ring
  rw [h0, hmodes]
  ring

theorem pairGramMean_displacedModes_right (L : Site) (P U B C : Weight) (x y : ℝ)
    (b : «ι») (u v z : X) :
    pairGramMean L P (displacedModes U B C x y) b u v z =
      pairGramMean L P U b u v z + x * pairGramMean L P C b u v z +
      y * pairGramMean L P B b u v z := by
  rw [pairGramMean_comm, pairGramMean_displacedModes_left, pairGramMean_comm L U P,
    pairGramMean_comm L C P, pairGramMean_comm L B P]

/-- **Exact quadratic polynomial decomposition of `formalMean` for `displacedPair U B y`**:
`formalMean₀(U + y • B) = formalMean₀(U) + y * formalMean₁(U, B) + y² * (-g₀(B, B))`. -/
theorem formalMean_displacedPair (L : Site) (U B : Weight) (y : ℝ) (b : «ι») (u v z : X) :
    let V := displacedPair U B y
    (mixedChartLift L V V V 0).formalMean b (L.chart b) u v z =
      (mixedChartLift L U U U 0).formalMean b (L.chart b) u v z +
      y * (mixedChartLift L U B U 1).formalMean b (L.chart b) u v z +
      y ^ 2 * (-pairGramMean L B B b u v z) := by
  intro V
  change quarticPacketComponent (L.chart b) u v L.demand.val z - pairGramMean L V V b u v z =
    (quarticPacketComponent (L.chart b) u v L.demand.val z - pairGramMean L U U b u v z) +
    y * (-(pairGramMean L U B b u v z + pairGramMean L B U b u v z)) +
    y ^ 2 * (-pairGramMean L B B b u v z)
  rw [pairGramMean_displacedPair_left, pairGramMean_displacedPair_right, pairGramMean_displacedPair_right]
  ring

/-- **Exact 6-term quadratic polynomial decomposition of `formalMean` for `displacedModes U B C x y`**:
expresses `formalMean₀(U + x • C + y • B)` as an exact linear combination of the 6 base-pair
formal means `(U,U)`, `(U,B)`, `(U,C)`, `(B,B)`, `(B,C)`, `(C,C)`. -/
theorem formalMean_displacedModes (L : Site) (U B C : Weight) (x y : ℝ) (b : «ι») (u v z : X) :
    let V := displacedModes U B C x y
    (mixedChartLift L V V V 0).formalMean b (L.chart b) u v z =
      (mixedChartLift L U U U 0).formalMean b (L.chart b) u v z +
      y * (mixedChartLift L U B U 1).formalMean b (L.chart b) u v z +
      x * (-(pairGramMean L U C b u v z + pairGramMean L C U b u v z)) +
      y ^ 2 * (-pairGramMean L B B b u v z) +
      (x * y) * (-(pairGramMean L B C b u v z + pairGramMean L C B b u v z)) +
      x ^ 2 * (-pairGramMean L C C b u v z) := by
  intro V
  change quarticPacketComponent (L.chart b) u v L.demand.val z - pairGramMean L V V b u v z =
    (quarticPacketComponent (L.chart b) u v L.demand.val z - pairGramMean L U U b u v z) +
    y * (-(pairGramMean L U B b u v z + pairGramMean L B U b u v z)) +
    x * (-(pairGramMean L U C b u v z + pairGramMean L C U b u v z)) +
    y ^ 2 * (-pairGramMean L B B b u v z) +
    (x * y) * (-(pairGramMean L B C b u v z + pairGramMean L C B b u v z)) +
    x ^ 2 * (-pairGramMean L C C b u v z)
  rw [pairGramMean_displacedModes_left, pairGramMean_displacedModes_right,
    pairGramMean_displacedModes_right, pairGramMean_displacedModes_right]
  ring

/-- Stage-basis form separating stage-2 `formalMean` (`-cross₀(U, C) - g₀(B, B)`) from the
extra `(x - y²) * g₀(B, B)` term. On the `.plus`/`.minus` wings (`x = 2t, y = ±2√t`),
`x - y² = -2t`; on `.axis` (`x = -2t, y = 0`), `x - y² = -2t`. -/
theorem formalMean_displacedModes_stageBasis (L : Site) (U B C : Weight) (x y : ℝ)
    (b : «ι») (u v z : X) :
    let V := displacedModes U B C x y
    (mixedChartLift L V V V 0).formalMean b (L.chart b) u v z =
      (mixedChartLift L U U U 0).formalMean b (L.chart b) u v z +
      y * (mixedChartLift L U B U 1).formalMean b (L.chart b) u v z +
      x * (mixedChartLift L U B C 2).formalMean b (L.chart b) u v z +
      (x - y ^ 2) * pairGramMean L B B b u v z +
      (x * y) * (-(pairGramMean L B C b u v z + pairGramMean L C B b u v z)) +
      x ^ 2 * (-pairGramMean L C C b u v z) := by
  intro V
  rw [formalMean_displacedModes]
  change _ = _ + _ + x * (-(pairGramMean L U C b u v z + pairGramMean L C U b u v z +
    pairGramMean L B B b u v z)) + _ + _ + _
  ring

/-- Three-wing polarization of the displaced formal means recovers the exact stage-2
`formalMean` (`-cross₀(U, C) - g₀(B, B)`) for every `t > 0`. -/
theorem formalMean_three_wing_polarization (L : Site) (U B C : Weight) {t : ℝ} (ht : 0 < t)
    (b : «ι») (u v z : X) :
    let f := fun x y : ℝ ↦
      let V := displacedModes U B C x y
      (mixedChartLift L V V V 0).formalMean b (L.chart b) u v z
    project t (f (2 * t) (2 * Real.sqrt t)) (f (2 * t) (-2 * Real.sqrt t)) (f (-2 * t) 0) =
      (mixedChartLift L U B C 2).formalMean b (L.chart b) u v z := by
  intro f
  dsimp only [f, project]
  rw [formalMean_displacedModes, formalMean_displacedModes, formalMean_displacedModes]
  change (8 * t)⁻¹ * _ = -(pairGramMean L U C b u v z + pairGramMean L C U b u v z +
    pairGramMean L B B b u v z)
  rw [mul_pow (2 : ℝ) (Real.sqrt t), mul_pow (-2 : ℝ) (Real.sqrt t), Real.sq_sqrt ht.le]
  have ht0 : t ≠ 0 := ht.ne'
  field_simp
  ring

/-- Self-contained normal-mean approximation packet for an arbitrary chart scalar target
`target : «ι» → X → X → X → ℝ` with explicit movement and error budgets `(movePrice, errPrice)`. -/
structure BaseMeanPacket (L : Site) (m : ℕ) (target : «ι» → X → X → X → ℝ)
    (movePrice errPrice : ℝ) where
  count : ℕ
  summands : Fin count → QuarticMeanField n M
  meanValue : «ι» → X → ℝ
  meanError : «ι» → X → ℕ → ℝ
  meanPos : ∀ b z, z ∈ L.obs b →
    meanObservationPrice ((finiteNormalMean Finset.univ summands).field ∘ ((L.chart b).symm : X → M))
      z m L.δ ≤ meanValue b z
  meanMove : ∀ b z, z ∈ L.obs b →
    (Real.sqrt L.amplitude) ^ 2 * meanValue b z ≤
      movePrice * (L.amplitude ^ ((2 : ℝ) / 2 - 1 / 40) * L.δ ^ (-3 * (1 : ℝ) / 2))
  meanLast : ∀ b z, z ∈ L.obs b → ∀ k ≤ m,
    (Real.sqrt L.amplitude) ^ 2 * meanError b z k ≤ errPrice * L.amplitude ^ (2 + 1 / 8 : ℝ)
  approx : ∀ b z, z ∈ L.obs b → ∀ k ≤ m, ∀ u v : X,
    ∃ (O : Set X) (read : Fin count → X → X → X → ℝ) (continuum : X → ℝ) (e₁ e₂ : ℝ),
      IsOpen O ∧ z ∈ O ∧
      (∀ a, NormalMeanReading L.G (L.chart b) L.slope (summands a) O (read a)) ∧
      e₁ + e₂ ≤ meanError b z k * (‖u‖ * ‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y ↦ target b u v y - continuum y) z k L.δ e₁) ∧
      Nonempty (QuarticComponentJet (fun y ↦ continuum y - ∑ a, read a u v y) z k L.δ e₂)

/-- Scale a `BaseMeanPacket` by any constant `c : ℝ`, multiplying its budgets by `|c|`. -/
def BaseMeanPacket.scale {L : Site} {m : ℕ} {target : «ι» → X → X → X → ℝ}
    {movePrice errPrice : ℝ} (c : ℝ) (P : BaseMeanPacket L m target movePrice errPrice) :
    BaseMeanPacket L m (fun b u v z ↦ c * target b u v z) (|c| * movePrice) (|c| * errPrice) where
  count := P.count
  summands := fun a ↦ scaleMeanField c (P.summands a)
  meanValue := fun b z ↦ |c| * P.meanValue b z
  meanError := fun b z k ↦ |c| * P.meanError b z k
  meanPos := fun b z hz ↦ by
    have ht : z ∈ (L.chart b).target :=
      nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
    have hsm : ContDiffOn ℝ ∞ ((finiteNormalMean Finset.univ P.summands).field ∘
        ((L.chart b).symm : X → M)) (L.chart b).target :=
      ((finiteNormalMean Finset.univ P.summands).smooth.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas
          (nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) _ _))).contDiffOn
    have heq : (finiteNormalMean Finset.univ (fun a ↦ scaleMeanField c (P.summands a))).field ∘
        ((L.chart b).symm : X → M) =
        c • ((finiteNormalMean Finset.univ P.summands).field ∘ ((L.chart b).symm : X → M)) := by
      funext y
      change (finiteNormalMean Finset.univ (fun a ↦ scaleMeanField c (P.summands a))).field
        ((L.chart b).symm y) = c • (finiteNormalMean Finset.univ P.summands).field ((L.chart b).symm y)
      rw [finiteNormalMean_scale_field]
      rfl
    rw [heq]
    exact (meanObservationPrice_const_smul_le (L.chart b).open_target ht hsm c).trans
      (mul_le_mul_of_nonneg_left (P.meanPos b z hz) (abs_nonneg c))
  meanMove := fun b z hz ↦ by
    calc
      (Real.sqrt L.amplitude) ^ 2 * (|c| * P.meanValue b z)
          = |c| * ((Real.sqrt L.amplitude) ^ 2 * P.meanValue b z) := by ring
      _ ≤ |c| * (movePrice * (L.amplitude ^ ((2 : ℝ) / 2 - 1 / 40) * L.δ ^ (-3 * (1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (P.meanMove b z hz) (abs_nonneg c)
      _ = (|c| * movePrice) * (L.amplitude ^ ((2 : ℝ) / 2 - 1 / 40) * L.δ ^ (-3 * (1 : ℝ) / 2)) := by ring
  meanLast := fun b z hz k hk ↦ by
    calc
      (Real.sqrt L.amplitude) ^ 2 * (|c| * P.meanError b z k)
          = |c| * ((Real.sqrt L.amplitude) ^ 2 * P.meanError b z k) := by ring
      _ ≤ |c| * (errPrice * L.amplitude ^ (2 + 1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left (P.meanLast b z hz k hk) (abs_nonneg c)
      _ = (|c| * errPrice) * L.amplitude ^ (2 + 1 / 8 : ℝ) := by ring
  approx := fun b z hz k hk u v ↦ by
    obtain ⟨O, read, cont, e₁, e₂, opO, zO, hread, hle, ⟨j₁⟩, ⟨j₂⟩⟩ := P.approx b z hz k hk u v
    refine ⟨O, fun a u' v' y ↦ c * read a u' v' y, fun y ↦ c * cont y, |c| * e₁, |c| * e₂,
      opO, zO, fun a ↦ NormalMeanReading.scale (hread a) c, ?_, ?_, ?_⟩
    · calc
        |c| * e₁ + |c| * e₂ = |c| * (e₁ + e₂) := (mul_add _ _ _).symm
        _ ≤ |c| * (P.meanError b z k * (‖u‖ * ‖v‖)) := mul_le_mul_of_nonneg_left hle (abs_nonneg c)
        _ = (|c| * P.meanError b z k) * (‖u‖ * ‖v‖) := by ring
    · exact ⟨QuarticComponentJet.congr (fun y ↦ by ring) (QuarticComponentJet.scale c j₁)⟩
    · exact ⟨QuarticComponentJet.congr (fun y ↦ by rw [← Finset.mul_sum]; ring)
        (QuarticComponentJet.scale c j₂)⟩

/-- Add two `BaseMeanPacket`s by concatenating their normal-mean summands and summing budgets. -/
def BaseMeanPacket.add {L : Site} {m : ℕ} {t₁ t₂ : «ι» → X → X → X → ℝ}
    {M₁ E₁ M₂ E₂ : ℝ} (P₁ : BaseMeanPacket L m t₁ M₁ E₁) (P₂ : BaseMeanPacket L m t₂ M₂ E₂) :
    BaseMeanPacket L m (fun b u v z ↦ t₁ b u v z + t₂ b u v z) (M₁ + M₂) (E₁ + E₂) where
  count := Fintype.card (Fin P₁.count ⊕ Fin P₂.count)
  summands := concatMeanFields P₁.summands P₂.summands
  meanValue := fun b z ↦ P₁.meanValue b z + P₂.meanValue b z
  meanError := fun b z k ↦ P₁.meanError b z k + P₂.meanError b z k
  meanPos := fun b z hz ↦ by
    have ht : z ∈ (L.chart b).target :=
      nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
    have hsm (P : QuarticMeanField n M) :
        ContDiffOn ℝ ∞ (P.field ∘ ((L.chart b).symm : X → M)) (L.chart b).target :=
      (P.smooth.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas
          (nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) _ _))).contDiffOn
    have heq : (finiteNormalMean Finset.univ (concatMeanFields P₁.summands P₂.summands)).field ∘
        ((L.chart b).symm : X → M) =
        ((finiteNormalMean Finset.univ P₁.summands).field ∘ ((L.chart b).symm : X → M)) +
        ((finiteNormalMean Finset.univ P₂.summands).field ∘ ((L.chart b).symm : X → M)) := by
      funext y
      change (finiteNormalMean Finset.univ (concatMeanFields P₁.summands P₂.summands)).field
        ((L.chart b).symm y) = _
      rw [finiteNormalMean_concat_field]
      rfl
    rw [heq]
    exact (meanObservationPrice_add_le (L.chart b).open_target ht
      (hsm (finiteNormalMean Finset.univ P₁.summands))
      (hsm (finiteNormalMean Finset.univ P₂.summands))
      (Real.rpow_nonneg L.positive.le _)).trans
      (add_le_add (P₁.meanPos b z hz) (P₂.meanPos b z hz))
  meanMove := fun b z hz ↦ by
    rw [mul_add]
    exact (add_le_add (P₁.meanMove b z hz) (P₂.meanMove b z hz)).trans_eq (add_mul _ _ _).symm
  meanLast := fun b z hz k hk ↦ by
    rw [mul_add]
    exact (add_le_add (P₁.meanLast b z hz k hk) (P₂.meanLast b z hz k hk)).trans_eq (add_mul _ _ _).symm
  approx := fun b z hz k hk u v ↦ by
    obtain ⟨O₁, r₁, c₁, e₁₁, e₁₂, op₁, z₁, hr₁, hb₁, ⟨j₁₁⟩, ⟨j₁₂⟩⟩ := P₁.approx b z hz k hk u v
    obtain ⟨O₂, r₂, c₂, e₂₁, e₂₂, op₂, z₂, hr₂, hb₂, ⟨j₂₁⟩, ⟨j₂₂⟩⟩ := P₂.approx b z hz k hk u v
    have hδ : 0 ≤ L.δ := Real.rpow_nonneg L.positive.le _
    let J := Fin P₁.count ⊕ Fin P₂.count
    let eqJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
    let read : Fin (Fintype.card J) → X → X → X → ℝ := fun a ↦ match eqJ.symm a with
      | .inl i => r₁ i
      | .inr j => r₂ j
    have hread (a : Fin (Fintype.card J)) :
        NormalMeanReading L.G (L.chart b) L.slope (concatMeanFields P₁.summands P₂.summands a)
          (O₁ ∩ O₂) (read a) := by
      have mono {P : QuarticMeanField n M} {O O' : Set X} {r : X → X → X → ℝ}
          (hsub : O' ⊆ O) (h : NormalMeanReading L.G (L.chart b) L.slope P O r) :
          NormalMeanReading L.G (L.chart b) L.slope P O' r := by
        cases h with
        | active Ch inside same ann =>
          exact NormalMeanReading.active Ch (hsub.trans inside) (same.mono hsub)
            (fun y hy ↦ ann y (hsub hy))
        | inactive outside =>
          exact NormalMeanReading.inactive fun y hy ↦ outside y (hsub hy)
      dsimp only [concatMeanFields, read]
      cases h : eqJ.symm a with
      | inl i => exact mono Set.inter_subset_left (hr₁ i)
      | inr j => exact mono Set.inter_subset_right (hr₂ j)
    have hsum_read (y : X) : (∑ a, read a u v y) = (∑ i, r₁ i u v y) + (∑ j, r₂ j u v y) := by
      let g : J → ℝ := fun s ↦ match s with
        | .inl i => r₁ i u v y
        | .inr j => r₂ j u v y
      have hmatch (a : Fin (Fintype.card J)) : read a u v y = g (eqJ.symm a) := by
        dsimp only [read, g]
        cases eqJ.symm a <;> rfl
      simp_rw [hmatch]
      rw [Equiv.sum_comp eqJ.symm g, Fintype.sum_sum_type]
    refine ⟨O₁ ∩ O₂, read, fun y ↦ c₁ y + c₂ y, e₁₁ + e₂₁, e₁₂ + e₂₂,
      op₁.inter op₂, ⟨z₁, z₂⟩, hread, ?_, ?_, ?_⟩
    · calc
        (e₁₁ + e₂₁) + (e₁₂ + e₂₂) = (e₁₁ + e₁₂) + (e₂₁ + e₂₂) := by ring
        _ ≤ P₁.meanError b z k * (‖u‖ * ‖v‖) + P₂.meanError b z k * (‖u‖ * ‖v‖) :=
            add_le_add hb₁ hb₂
        _ = (P₁.meanError b z k + P₂.meanError b z k) * (‖u‖ * ‖v‖) := (add_mul _ _ _).symm
    · exact ⟨QuarticComponentJet.congr (fun y ↦ by ring) (QuarticComponentJet.add hδ j₁₁ j₂₁)⟩
    · exact ⟨QuarticComponentJet.congr (fun y ↦ by rw [hsum_read y]; ring)
        (QuarticComponentJet.add hδ j₁₂ j₂₂)⟩

/-- Rewrite the target and enlarge budgets of a `BaseMeanPacket`. -/
def BaseMeanPacket.congrEnlarge {L : Site} {m : ℕ} {t₁ t₂ : «ι» → X → X → X → ℝ}
    {M₁ E₁ M₂ E₂ : ℝ} (ht : ∀ b u v z, t₁ b u v z = t₂ b u v z)
    (hM : M₁ ≤ M₂) (hE : E₁ ≤ E₂) (P : BaseMeanPacket L m t₁ M₁ E₁) :
    BaseMeanPacket L m t₂ M₂ E₂ where
  count := P.count
  summands := P.summands
  meanValue := P.meanValue
  meanError := P.meanError
  meanPos := P.meanPos
  meanMove := fun b z hz ↦ (P.meanMove b z hz).trans
    (mul_le_mul_of_nonneg_right hM
      (mul_nonneg (Real.rpow_nonneg L.positive.le _) (Real.rpow_nonneg (Real.rpow_nonneg L.positive.le _) _)))
  meanLast := fun b z hz k hk ↦ (P.meanLast b z hz k hk).trans
    (mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg L.positive.le _))
  approx := fun b z hz k hk u v ↦ by
    obtain ⟨O, read, cont, e₁, e₂, opO, zO, hread, hle, ⟨j₁⟩, j₂⟩ := P.approx b z hz k hk u v
    exact ⟨O, read, cont, e₁, e₂, opO, zO, hread, hle,
      ⟨QuarticComponentJet.congr (fun y ↦ by rw [ht b u v y]) j₁⟩, j₂⟩

/-- Any `BaseMeanPacket` targeting `(mixedChartLift L V V V 0).formalMean` immediately supplies
`CarrierFourierCells.RemainingMeanErrors` for ANY `CarrierFourierCells` of `V`. -/
theorem BaseMeanPacket.toRemainingMeanErrors {Cut S F : Type*} {q : ℕ}
    [Fintype Cut] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ) (V : Weight) (d₀ : ℕ)
    (G : CarrierFourierCells (M := M) (n := n) (Cut := Cut) (S := S) (F := F) (q := q)
      (site.withMaterialPhases phase wave) V d₀)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (d m : ℕ) (gain price T M₀ E₀ : ℝ)
    (P : BaseMeanPacket (site.withMaterialPhases phase wave) m
      (fun b u v z ↦ (mixedChartLift (site.withMaterialPhases phase wave) V V V 0).formalMean
        b ((site.withMaterialPhases phase wave).chart b) u v z) M₀ E₀) :
    let Lₚ := site.withMaterialPhases phase wave
    G.RemainingMeanErrors site phase wave V d₀ j d m gain price T Lₚ.δ
      P.meanValue P.meanError Lₚ.slope Finset.univ P.summands := by
  intro Lₚ b z hz k hk u v
  obtain ⟨O, read, cont, e₁, e₂, opO, zO, hread, hle, j₁, j₂⟩ := P.approx b z hz k hk u v
  exact ⟨O, read, cont, e₁, e₂, opO, zO, fun a _ ↦ hread a, hle, j₁, j₂⟩

/-- **Degree-2 Displaced-Pair Polynomial Mean Packet (`U + y • B`)**:
given 3 base-pair packets (`P_UU` for stage-0 `formalMean`, `P_UB` for stage-1 `formalMean`
at natural `δ^(-3/2)` scale, and `P_BB` for `-pairGramMean L B B` at natural `δ^(-3)` scale)
and any `|y| ≤ 2 * L.δ^(3/2)`, constructs a complete `BaseMeanPacket` for `displacedPair U B y`
with explicit `O(1)` movement budget `M₀ + 2 * M₁ + 4 * M₂` and error budget `E₀ + 2 * E₁ + 4 * E₂`! -/
def displacedPair_meanPacket (L : Site) (m : ℕ) (U B : Weight) (y : ℝ)
    (hy : |y| ≤ 2 * L.δ ^ (3 / 2 : ℝ))
    {M₀ E₀ M₁ E₁ M₂ E₂ : ℝ} (hM₁ : 0 ≤ M₁) (hE₁ : 0 ≤ E₁) (hM₂ : 0 ≤ M₂) (hE₂ : 0 ≤ E₂)
    (P_UU : BaseMeanPacket L m (fun b u v z ↦ (mixedChartLift L U U U 0).formalMean b (L.chart b) u v z)
      M₀ E₀)
    (P_UB : BaseMeanPacket L m (fun b u v z ↦ (mixedChartLift L U B U 1).formalMean b (L.chart b) u v z)
      (M₁ * L.δ ^ (-3 / 2 : ℝ)) (E₁ * L.δ ^ (-3 / 2 : ℝ)))
    (P_BB : BaseMeanPacket L m (fun b u v z ↦ -pairGramMean L B B b u v z)
      (M₂ * L.δ ^ (-3 : ℝ)) (E₂ * L.δ ^ (-3 : ℝ))) :
    let V := displacedPair U B y
    BaseMeanPacket L m (fun b u v z ↦ (mixedChartLift L V V V 0).formalMean b (L.chart b) u v z)
      (M₀ + 2 * M₁ + 4 * M₂) (E₀ + 2 * E₁ + 4 * E₂) := by
  intro V
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have hy1 : |y| * L.δ ^ (-3 / 2 : ℝ) ≤ 2 := by
    have hc : (2 * L.δ ^ (3 / 2 : ℝ)) * L.δ ^ (-3 / 2 : ℝ) = 2 := by
      rw [mul_assoc, ← Real.rpow_add dp, show (3 / 2 : ℝ) + (-3 / 2 : ℝ) = 0 by norm_num,
        Real.rpow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg dp.le _)).trans_eq hc
  have hy2 : |y ^ 2| * L.δ ^ (-3 : ℝ) ≤ 4 := by
    have hsq : |y ^ 2| ≤ 4 * L.δ ^ (3 : ℝ) := by
      rw [abs_pow]
      calc
        |y| ^ 2 ≤ (2 * L.δ ^ (3 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg y) hy 2
        _ = 4 * (L.δ ^ (3 / 2 : ℝ)) ^ 2 := by ring
        _ = 4 * L.δ ^ (3 : ℝ) := by
          rw [← Real.rpow_natCast (L.δ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul dp.le]
          congr 2; norm_num
    have hc : (4 * L.δ ^ (3 : ℝ)) * L.δ ^ (-3 : ℝ) = 4 := by
      rw [mul_assoc, ← Real.rpow_add dp, show (3 : ℝ) + (-3 : ℝ) = 0 by norm_num,
        Real.rpow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg dp.le _)).trans_eq hc
  have hM : M₀ + |y| * (M₁ * L.δ ^ (-3 / 2 : ℝ)) + |y ^ 2| * (M₂ * L.δ ^ (-3 : ℝ)) ≤
      M₀ + 2 * M₁ + 4 * M₂ := by
    have h1 : |y| * (M₁ * L.δ ^ (-3 / 2 : ℝ)) ≤ 2 * M₁ := by
      rw [show |y| * (M₁ * L.δ ^ (-3 / 2 : ℝ)) = M₁ * (|y| * L.δ ^ (-3 / 2 : ℝ)) by ring]
      exact (mul_le_mul_of_nonneg_left hy1 hM₁).trans_eq (mul_comm _ _)
    have h2 : |y ^ 2| * (M₂ * L.δ ^ (-3 : ℝ)) ≤ 4 * M₂ := by
      rw [show |y ^ 2| * (M₂ * L.δ ^ (-3 : ℝ)) = M₂ * (|y ^ 2| * L.δ ^ (-3 : ℝ)) by ring]
      exact (mul_le_mul_of_nonneg_left hy2 hM₂).trans_eq (mul_comm _ _)
    linarith only [h1, h2]
  have hE : E₀ + |y| * (E₁ * L.δ ^ (-3 / 2 : ℝ)) + |y ^ 2| * (E₂ * L.δ ^ (-3 : ℝ)) ≤
      E₀ + 2 * E₁ + 4 * E₂ := by
    have h1 : |y| * (E₁ * L.δ ^ (-3 / 2 : ℝ)) ≤ 2 * E₁ := by
      rw [show |y| * (E₁ * L.δ ^ (-3 / 2 : ℝ)) = E₁ * (|y| * L.δ ^ (-3 / 2 : ℝ)) by ring]
      exact (mul_le_mul_of_nonneg_left hy1 hE₁).trans_eq (mul_comm _ _)
    have h2 : |y ^ 2| * (E₂ * L.δ ^ (-3 : ℝ)) ≤ 4 * E₂ := by
      rw [show |y ^ 2| * (E₂ * L.δ ^ (-3 : ℝ)) = E₂ * (|y ^ 2| * L.δ ^ (-3 : ℝ)) by ring]
      exact (mul_le_mul_of_nonneg_left hy2 hE₂).trans_eq (mul_comm _ _)
    linarith only [h1, h2]
  exact ((P_UU.add (P_UB.scale y)).add (P_BB.scale (y ^ 2))).congrEnlarge
    (fun b u v z ↦ (formalMean_displacedPair L U B y b u v z).symm) hM hE

/-- **Degree-3 Full 3-Wing Polynomial Mean Packet (`U + x • C + y • B`)**:
given the 6 base-pair packets (`UU`, `UB`, `UC`, `BB`, `BC`, `CC`) at their exact natural
`δ`-scales (`1`, `δ^(-3/2)`, `δ^(-3)`, `δ^(-3)`, `δ^(-9/2)`, `δ^(-6)`), for EVERY polarization
wing `Wing t x y` with `0 < t ≤ L.δ^3`, constructs a complete `BaseMeanPacket` for
`displacedModes U B C x y` with pure `O(1)` movement budget
`M_UU + 2*M_UB + 2*M_UC + 4*M_BB + 4*M_BC + 4*M_CC` and error budget
`E_UU + 2*E_UB + 2*E_UC + 4*E_BB + 4*E_BC + 4*E_CC`! -/
def displacedModes_meanPacket (L : Site) (m : ℕ) (U B C : Weight)
    {t x y : ℝ} (ht : 0 < t) (ht_le : t ≤ L.δ ^ 3) (side : Wing t x y)
    {M_UU E_UU M_UB E_UB M_UC E_UC M_BB E_BB M_BC E_BC M_CC E_CC : ℝ}
    (hM_UB : 0 ≤ M_UB) (hE_UB : 0 ≤ E_UB) (hM_UC : 0 ≤ M_UC) (hE_UC : 0 ≤ E_UC)
    (hM_BB : 0 ≤ M_BB) (hE_BB : 0 ≤ E_BB) (hM_BC : 0 ≤ M_BC) (hE_BC : 0 ≤ E_BC)
    (hM_CC : 0 ≤ M_CC) (hE_CC : 0 ≤ E_CC)
    (P_UU : BaseMeanPacket L m (fun b u v z ↦ (mixedChartLift L U U U 0).formalMean b (L.chart b) u v z)
      M_UU E_UU)
    (P_UB : BaseMeanPacket L m (fun b u v z ↦ (mixedChartLift L U B U 1).formalMean b (L.chart b) u v z)
      (M_UB * L.δ ^ (-3 / 2 : ℝ)) (E_UB * L.δ ^ (-3 / 2 : ℝ)))
    (P_UC : BaseMeanPacket L m (fun b u v z ↦ -(pairGramMean L U C b u v z + pairGramMean L C U b u v z))
      (M_UC * L.δ ^ (-3 : ℝ)) (E_UC * L.δ ^ (-3 : ℝ)))
    (P_BB : BaseMeanPacket L m (fun b u v z ↦ -pairGramMean L B B b u v z)
      (M_BB * L.δ ^ (-3 : ℝ)) (E_BB * L.δ ^ (-3 : ℝ)))
    (P_BC : BaseMeanPacket L m (fun b u v z ↦ -(pairGramMean L B C b u v z + pairGramMean L C B b u v z))
      (M_BC * L.δ ^ (-9 / 2 : ℝ)) (E_BC * L.δ ^ (-9 / 2 : ℝ)))
    (P_CC : BaseMeanPacket L m (fun b u v z ↦ -pairGramMean L C C b u v z)
      (M_CC * L.δ ^ (-6 : ℝ)) (E_CC * L.δ ^ (-6 : ℝ))) :
    let V := displacedModes U B C x y
    BaseMeanPacket L m (fun b u v z ↦ (mixedChartLift L V V V 0).formalMean b (L.chart b) u v z)
      (M_UU + 2 * M_UB + 2 * M_UC + 4 * M_BB + 4 * M_BC + 4 * M_CC)
      (E_UU + 2 * E_UB + 2 * E_UC + 4 * E_BB + 4 * E_BC + 4 * E_CC) := by
  intro V
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have fit := wing_abs_bounds ht side
  have hx_le : |x| ≤ 2 * L.δ ^ (3 : ℝ) := by
    have h1 := fit.1
    rw [Real.sq_sqrt ht.le] at h1
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith only [h1, ht_le]
  have hy_le : |y| ≤ 2 * L.δ ^ (3 / 2 : ℝ) := by
    have h2 := fit.2
    rw [pow_one] at h2
    have hsq : Real.sqrt t ≤ L.δ ^ (3 / 2 : ℝ) := by
      calc
        Real.sqrt t ≤ Real.sqrt (L.δ ^ 3) := Real.sqrt_le_sqrt ht_le
        _ = L.δ ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul dp.le]
          congr 1; norm_num
    linarith only [h2, hsq]
  have hy1 : |y| * L.δ ^ (-3 / 2 : ℝ) ≤ 2 := by
    have hc : (2 * L.δ ^ (3 / 2 : ℝ)) * L.δ ^ (-3 / 2 : ℝ) = 2 := by
      rw [mul_assoc, ← Real.rpow_add dp, show (3 / 2 : ℝ) + (-3 / 2 : ℝ) = 0 by norm_num,
        Real.rpow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_right hy_le (Real.rpow_nonneg dp.le _)).trans_eq hc
  have hx1 : |x| * L.δ ^ (-3 : ℝ) ≤ 2 := by
    have hc : (2 * L.δ ^ (3 : ℝ)) * L.δ ^ (-3 : ℝ) = 2 := by
      rw [mul_assoc, ← Real.rpow_add dp, show (3 : ℝ) + (-3 : ℝ) = 0 by norm_num,
        Real.rpow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_right hx_le (Real.rpow_nonneg dp.le _)).trans_eq hc
  have hy2 : |y ^ 2| * L.δ ^ (-3 : ℝ) ≤ 4 := by
    rw [abs_pow]
    have hsq : |y| ^ 2 * L.δ ^ (-3 : ℝ) = (|y| * L.δ ^ (-3 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (L.δ ^ (-3 / 2 : ℝ)) 2, ← Real.rpow_mul dp.le]
      congr 2; norm_num
    rw [hsq]
    exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg y) (Real.rpow_nonneg dp.le _)) hy1 2).trans_eq (by norm_num)
  have hxy : |x * y| * L.δ ^ (-9 / 2 : ℝ) ≤ 4 := by
    rw [abs_mul]
    have hfac : |x| * |y| * L.δ ^ (-9 / 2 : ℝ) = (|x| * L.δ ^ (-3 : ℝ)) * (|y| * L.δ ^ (-3 / 2 : ℝ)) := by
      have hp : L.δ ^ (-9 / 2 : ℝ) = L.δ ^ (-3 : ℝ) * L.δ ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_add dp]; congr 1; norm_num
      rw [hp]; ring
    rw [hfac]
    exact (mul_le_mul hx1 hy1 (mul_nonneg (abs_nonneg y) (Real.rpow_nonneg dp.le _)) (by norm_num)).trans_eq (by norm_num)
  have hx2 : |x ^ 2| * L.δ ^ (-6 : ℝ) ≤ 4 := by
    rw [abs_pow]
    have hsq : |x| ^ 2 * L.δ ^ (-6 : ℝ) = (|x| * L.δ ^ (-3 : ℝ)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (L.δ ^ (-3 : ℝ)) 2, ← Real.rpow_mul dp.le]
      congr 2; norm_num
    rw [hsq]
    exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg x) (Real.rpow_nonneg dp.le _)) hx1 2).trans_eq (by norm_num)
  have scaleBound (a b c d : ℝ) (ha : 0 ≤ a) (hbd : b * c ≤ d) : b * (a * c) ≤ d * a := by
    rw [show b * (a * c) = a * (b * c) by ring]
    exact (mul_le_mul_of_nonneg_left hbd ha).trans_eq (mul_comm _ _)
  have hM : M_UU + |y| * (M_UB * L.δ ^ (-3 / 2 : ℝ)) + |x| * (M_UC * L.δ ^ (-3 : ℝ)) +
      |y ^ 2| * (M_BB * L.δ ^ (-3 : ℝ)) + |x * y| * (M_BC * L.δ ^ (-9 / 2 : ℝ)) +
      |x ^ 2| * (M_CC * L.δ ^ (-6 : ℝ)) ≤
      M_UU + 2 * M_UB + 2 * M_UC + 4 * M_BB + 4 * M_BC + 4 * M_CC := by
    linarith only [scaleBound M_UB _ _ 2 hM_UB hy1, scaleBound M_UC _ _ 2 hM_UC hx1,
      scaleBound M_BB _ _ 4 hM_BB hy2, scaleBound M_BC _ _ 4 hM_BC hxy,
      scaleBound M_CC _ _ 4 hM_CC hx2]
  have hE : E_UU + |y| * (E_UB * L.δ ^ (-3 / 2 : ℝ)) + |x| * (E_UC * L.δ ^ (-3 : ℝ)) +
      |y ^ 2| * (E_BB * L.δ ^ (-3 : ℝ)) + |x * y| * (E_BC * L.δ ^ (-9 / 2 : ℝ)) +
      |x ^ 2| * (E_CC * L.δ ^ (-6 : ℝ)) ≤
      E_UU + 2 * E_UB + 2 * E_UC + 4 * E_BB + 4 * E_BC + 4 * E_CC := by
    linarith only [scaleBound E_UB _ _ 2 hE_UB hy1, scaleBound E_UC _ _ 2 hE_UC hx1,
      scaleBound E_BB _ _ 4 hE_BB hy2, scaleBound E_BC _ _ 4 hE_BC hxy,
      scaleBound E_CC _ _ 4 hE_CC hx2]
  let combined :=
    (((((P_UU.add (P_UB.scale y)).add (P_UC.scale x)).add (P_BB.scale (y ^ 2))).add
      (P_BC.scale (x * y))).add (P_CC.scale (x ^ 2)))
  exact combined.congrEnlarge (fun b u v z ↦ (formalMean_displacedModes L U B C x y b u v z).symm) hM hE

end DisplacedFormalMean

/-! ### Section 3: Arbitrary-mass material grid word geometry (`massCap = M`, covering `d₀ = 2, M = 4` and `d₀ = 3, M = 6`) -/

section ArbitraryMassGridWords

variable {κ «ι» J S F M : Type*} {n q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Q" => E q
local notation "IM" => 𝓘(ℝ, X)
local notation "Row" => κ →₀ ℤ
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Word" => MixedIntegerWord κ «ι» S F n q
local notation "Pos" => {a : ℝ // 0 < a}

omit [FiniteDimensional ℝ S] in
private theorem unit_material_input_at_mass (O Z K : Set X) (ell : ℝ) (N : ℕ) :
    IntegerReturnInput O Z K ell N 1 ((0 : X → StrongDual ℝ S), 0) := by
  refine ⟨contDiffOn_const, contDiffOn_const, fun _ _ _ ↦ ⟨rfl, rfl⟩, ?_⟩
  intro k _ x _
  have jet : ell ^ k * ‖iteratedFDeriv ℝ k (fun _ : X ↦ (0 : StrongDual ℝ S)) x‖ ≤ 1 := by
    cases k with
    | zero => simp
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : StrongDual ℝ S),
        Pi.zero_apply, norm_zero, mul_zero]
      exact zero_le_one
  exact ⟨jet, jet⟩

/-- Arbitrary-mass generalization of `MixedPhysicalSite.materialWord_unitGeometry`:
produces `wordsAtMass R.buffered massCap` for ANY `l¹`-mass cap `massCap : ℝ`. -/
theorem MixedPhysicalSite.materialWord_unitGeometry_at_mass (L : Site)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (R : MixedInverseRates) (massCap : ℝ) (N : ℕ) (i : «ι»)
    (label : Row) (exponent Δ : ℝ) (O Z K : Set X) (openO : IsOpen O) (sample : Z ⊆ O)
    (compact : IsCompact K) (body : K ⊆ Z) (target : O ⊆ (L.chart i).target)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (o : X)
    (chart : KernelAtlasChart
      (physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength) F o)
    (inside : O ⊆ chart.domain) (hd : 0 < Δ) (hΔ : Δ ≤ 1)
    (mass : (∑ l ∈ label.support, |(label l : ℝ)|) ≤ massCap)
    (phase : ∀ l ∈ label.support, ContDiffOn ℝ ∞ (L.phase i l) O)
    (first : ∀ x ∈ Z, ∀ l ∈ label.support, ‖fderiv ℝ (L.phase i l) x‖ ≤ R.phase) :
    let w := L.amplitude ^ exponent
    let ell := Real.sqrt w
    let «D» := L.materialWord j i label exponent Δ O Z K frame strength o chart
    (∀ l ∈ label.support, w ≤ L.wavelength i l) →
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, ∀ l ∈ label.support,
      ell ^ k * ‖iteratedFDeriv ℝ (k + 1) (L.phase i l) x‖ ≤ (R.phaseJet : ℝ) * Δ) →
    PhysicalSourceRowGeometry j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength O Z ell
      (Δ / 2) N R.immersion R.position (2 * (R.shapeJet : ℝ)) R.rightInverse R.frame R.strength →
    (∀ x ∈ O, Δ / 2 ≤ «D».kernelDet j β u w x) →
    (∀ x ∈ Z, ∀ k, ‖chart.inclusion x (u k)‖ ≤ R.kernel) →
    wordsAtMass R.buffered massCap j β u ({«D».blank with seed := 1} : Word)
      (L.chart i) L.G L.slope L.amplitude N := by
  intro w ell «D» fast phaseJet geo minor kernel
  refine ⟨(half_le_self hd.le).trans hΔ, openO, sample, target, compact, body, zero_lt_one, fast,
    mass, phase, first, ?_, geo.immersion, geo.gram, geo.position,
    fun _ _ v hv ↦ real_inner_self_pos.mpr hv, geo.onto, geo.reading, geo.normal, geo.components,
    geo.rows, geo.frameSmooth, geo.strengthSmooth, inside, minor, kernel, geo.inverse,
    geo.frameJets, unit_material_input_at_mass O Z K ell N⟩
  intro k h1 hk x hx l hl
  exact (phaseJet k h1 hk x hx l hl).trans_eq (by
    change (R.phaseJet : ℝ) * Δ = (2 * (R.phaseJet : ℝ)) * (Δ / 2)
    ring)

/-- Arbitrary-mass generalization of `MixedPhysicalSite.exists_materialWord_unitGeometry`. -/
theorem MixedPhysicalSite.exists_materialWord_unitGeometry_at_mass (L : Site)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (R : MixedInverseRates) (massCap : ℝ) (N : ℕ) (i : «ι»)
    (label : Row) (exponent Δ : ℝ) (U Z K : Set X) (openU : IsOpen U) (sample : Z ⊆ U)
    (compact : IsCompact K) (body : K ⊆ Z) (hd : 0 < Δ) (hΔ : Δ ≤ 1)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (o : X)
    (chart : KernelAtlasChart
      (physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength) F o)
    (inChart : Z ⊆ (L.chart i).target) (inKernel : Z ⊆ chart.domain)
    (mass : (∑ l ∈ label.support, |(label l : ℝ)|) ≤ massCap)
    (phase : ∀ l ∈ label.support, ContDiffOn ℝ ∞ (L.phase i l) U)
    (first : ∀ x ∈ Z, ∀ l ∈ label.support, ‖fderiv ℝ (L.phase i l) x‖ ≤ R.phase) :
    let w := L.amplitude ^ exponent
    let ell := Real.sqrt w
    let init := L.materialWord j i label exponent Δ U Z K frame strength o chart
    (∀ l ∈ label.support, w ≤ L.wavelength i l) →
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, ∀ l ∈ label.support,
      ell ^ k * ‖iteratedFDeriv ℝ (k + 1) (L.phase i l) x‖ ≤ (R.phaseJet : ℝ) * Δ) →
    PhysicalSourceRowGeometry j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength U Z ell
      (Δ / 2) N R.immersion R.position (2 * (R.shapeJet : ℝ)) R.rightInverse R.frame R.strength →
    (∀ x ∈ Z, Δ ≤ init.kernelDet j β u w x) →
    (∀ x ∈ Z, ∀ l, ‖chart.inclusion x (u l)‖ ≤ R.kernel) →
    ∃ (O : Set X) (δ : ℝ), IsOpen O ∧ Z ⊆ O ∧ O ⊆ U ∧ 0 < δ ∧ thickening δ K ⊆ O ∧
      let «D» := L.materialWord j i label exponent Δ O Z K frame strength o chart
      wordsAtMass R.buffered massCap j β u ({«D».blank with seed := 1} : Word)
        (L.chart i) L.G L.slope L.amplitude N := by
  intro w ell init fast phaseJet geo measured kernel
  let O₁ := (U ∩ (L.chart i).target) ∩ chart.domain
  have open₁ : IsOpen O₁ := (openU.inter (L.chart i).open_target).inter chart.isOpen_domain
  have keep₁ : Z ⊆ O₁ := fun x hx ↦ ⟨⟨sample hx, inChart hx⟩, inKernel hx⟩
  have toU : O₁ ⊆ U := fun x hx ↦ hx.1.1
  have cont := init.continuousOn_kernelDet j β u w open₁ (fun x hx ↦ hx.2)
    (fun l hl ↦ (phase l hl).mono toU)
  let O := interior {x | x ∈ O₁ ∧ Δ / 2 ≤ init.kernelDet j β u w x}
  have keep : Z ⊆ O := by
    intro x hx
    have nb := open₁.mem_nhds (keep₁ hx)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [nb, (cont.continuousAt nb).tendsto.eventually_const_lt
      ((half_lt_self hd).trans_le (measured x hx))] with y hy hm
    exact ⟨hy, hm.le⟩
  have included (x : X) (hx : x ∈ O) : x ∈ O₁ ∧ Δ / 2 ≤ init.kernelDet j β u w x :=
    @interior_subset _ _ {y | y ∈ O₁ ∧ Δ / 2 ≤ init.kernelDet j β u w y} _ hx
  have sub : O ⊆ U := fun x hx ↦ (included x hx).1.1.1
  obtain ⟨δ, hδ, pad⟩ := compact.exists_thickening_subset_open isOpen_interior (body.trans keep)
  refine ⟨O, δ, isOpen_interior, keep, sub, hδ, pad, ?_⟩
  have geom : PhysicalSourceRowGeometry j L.slope (L.G ∘ ((L.chart i).symm : X → M))
      frame strength O Z ell (Δ / 2) N R.immersion R.position (2 * (R.shapeJet : ℝ))
      R.rightInverse R.frame R.strength :=
    { geo with
      smooth := geo.smooth.mono sub
      immersion := fun x hx ↦ geo.immersion x (sub hx)
      rowSmooth := geo.rowSmooth.mono sub
      onto := fun x hx ↦ geo.onto x (sub hx)
      reading := fun x hx ↦ geo.reading x (sub hx)
      normal := fun x hx ↦ geo.normal x (sub hx)
      components := fun l ↦ (geo.components l).mono sub
      frameSmooth := geo.frameSmooth.mono sub
      strengthSmooth := geo.strengthSmooth.mono sub }
  exact MixedPhysicalSite.materialWord_unitGeometry_at_mass L j β u R massCap N i label exponent Δ
    O Z K isOpen_interior keep compact body (fun x hx ↦ (included x hx).1.1.2) frame strength o chart
    (fun x hx ↦ (included x hx).1.2) hd hΔ mass (fun l hl ↦ (phase l hl).mono sub) first fast
    phaseJet geom (fun x hx ↦ (included x hx).2) kernel

/-- Arbitrary-mass `unitBlank` directly from canonical `MaterialWordPatch.Measured` (which imposes
no mass cap!). -/
theorem MaterialWordPatch.Measured.unitBlank_at_mass [Fintype «ι»] [T2Space M] [DecidableEq κ]
    {L : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X} {i : «ι»}
    {P : MaterialWordPatch L j i F q} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {u : Module.Basis J ℝ F} {R : MixedInverseRates} {N : ℕ} {label : Row} {massCap : ℝ}
    (h : P.Measured β u R N label) (mass : (∑ l ∈ label.support, |(label l : ℝ)|) ≤ massCap) :
    ∃ (O : Set X) (δ : ℝ), IsOpen O ∧ P.samples ⊆ O ∧ O ⊆ P.domain ∧ 0 < δ ∧ thickening δ P.body ⊆ O ∧
      wordsAtMass R.buffered massCap j β u ({(P.cell label O).blank with seed := 1} : Word)
        (L.chart i) L.G L.slope L.amplitude N := by
  obtain ⟨openO, sample, compact, body, hd, hΔ, target, inKernel, phase, first, fast, jets,
    geometry, det, columns⟩ := h
  exact MixedPhysicalSite.exists_materialWord_unitGeometry_at_mass L j β u R massCap N i label
    P.exponent P.determinant P.domain P.samples P.body openO sample compact body hd hΔ P.frame
    P.strength P.center P.kernel target inKernel mass phase first fast jets geometry det columns

/-- Arbitrary-degree `d₀` grid unit blanks (`mass ≤ 2 * d₀`) from `MaterialWordPatch.Measured`. -/
theorem exists_carrier_materialGrid_unitBlanks [Fintype «ι»] [T2Space M] [DecidableEq κ]
    {Cut : Type*} [Fintype Cut] (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (R : MixedInverseRates)
    (N d₀ : ℕ) (origin : Cut → «ι») (P : Cut → Finset κ) (active : Cut → Set X) (V : Weight)
    (patch : ∀ c : Cut, Row → MaterialWordPatch L j (origin c) F q) :
    let f := fun c ↦ L.forcing V V V 0 (origin c)
    let selected := fun c ↦ selectedReturnWordSet (P c) (2 * d₀) (active c) (f c)
    (∀ c m, m ∈ selected c → (patch c m).Measured β u R N m) →
    (∀ c m, m ∈ selected c → active c ⊆ (patch c m).samples) →
    ∃ (domain : Cut → Row → Set X) (buffer : Cut → Row → ℝ),
      let geometry := fun c m ↦ (patch c m).cell m (domain c m)
      let words := mixedGridWord L selected origin geometry
      (∀ c m, m ∈ selected c → 0 < buffer c m ∧
        thickening (buffer c m) (patch c m).body ⊆ domain c m ∧
        active c ⊆ domain c m ∧ domain c m ⊆ (patch c m).domain) ∧
      ∀ a, wordsAtMass R.buffered ((2 * d₀ : ℕ) : ℝ) j β u ({(words a).blank with seed := 1} : Word)
        (L.chart (words a).source) L.G L.slope L.amplitude N := by
  classical
  intro f selected measured activeIn
  have get (c : Cut) (m : Row) (hit : m ∈ selected c) :=
    MaterialWordPatch.Measured.unitBlank_at_mass (measured c m hit) (selectedReturnWordSet_spec hit).2.2.1
  let domain := fun c m ↦ if hit : m ∈ selected c then (get c m hit).choose else (patch c m).domain
  let buffer := fun c m ↦ if hit : m ∈ selected c then (get c m hit).choose_spec.choose else 0
  refine ⟨domain, buffer, ?_⟩
  intro geometry words
  constructor
  · intro c m hit
    have b := (get c m hit).choose_spec.choose_spec
    simpa only [domain, buffer, hit, ↓reduceDIte] using
      And.intro b.2.2.2.1 (And.intro b.2.2.2.2.1 (And.intro ((activeIn c m hit).trans b.2.1) b.2.2.1))
  · intro a
    let c := mixedGridCell selected a
    let m := mixedGridLabel selected a
    have hit : m ∈ selected c := (mixedGridIndex selected a).2.property
    have b := (get c m hit).choose_spec.choose_spec
    change wordsAtMass R.buffered ((2 * d₀ : ℕ) : ℝ) j β u
      ({((patch c m).cell m (domain c m)).blank with seed := 1} : Word)
      (L.chart (origin c)) L.G L.slope L.amplitude N
    have hdom : domain c m = (get c m hit).choose := by simp only [domain, hit, ↓reduceDIte]
    rw [hdom]
    exact b.2.2.2.2.2

/-- Degree-2 specialization (`2 * 2 = 4`) producing canonical `R.buffered.words` (`MixedIntegerWord.Raw`). -/
theorem exists_deg2_materialGrid_unitBlanks [Fintype «ι»] [T2Space M] [DecidableEq κ]
    {Cut : Type*} [Fintype Cut] (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (R : MixedInverseRates)
    (N : ℕ) (origin : Cut → «ι») (P : Cut → Finset κ) (active : Cut → Set X) (V : Weight)
    (patch : ∀ c : Cut, Row → MaterialWordPatch L j (origin c) F q) :
    let f := fun c ↦ L.forcing V V V 0 (origin c)
    let selected := fun c ↦ selectedReturnWordSet (P c) 4 (active c) (f c)
    (∀ c m, m ∈ selected c → (patch c m).Measured β u R N m) →
    (∀ c m, m ∈ selected c → active c ⊆ (patch c m).samples) →
    ∃ (domain : Cut → Row → Set X) (buffer : Cut → Row → ℝ),
      let geometry := fun c m ↦ (patch c m).cell m (domain c m)
      let words := mixedGridWord L selected origin geometry
      (∀ c m, m ∈ selected c → 0 < buffer c m ∧
        thickening (buffer c m) (patch c m).body ⊆ domain c m ∧
        active c ⊆ domain c m ∧ domain c m ⊆ (patch c m).domain) ∧
      ∀ a, R.buffered.words j β u ({(words a).blank with seed := 1} : Word)
        (L.chart (words a).source) L.G L.slope L.amplitude N := by
  intro f selected measured activeIn
  obtain ⟨domain, buffer, hbuf, hraw⟩ :=
    exists_carrier_materialGrid_unitBlanks L j β u R N 2 origin P active V patch measured activeIn
  refine ⟨domain, buffer, hbuf, fun a ↦ (hraw a).toRaw (by norm_num)⟩

/-- Parameter-stripped helper: `iteratedFDeriv` of a finite linear combination of scalar maps. -/
private theorem iteratedFDeriv_finset_sum_mul_local {idx V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Finset idx) (c : idx → ℝ) (f : idx → V → ℝ) (k : ℕ) (x : V)
    (hf : ∀ l ∈ s, ContDiffAt ℝ k (f l) x) :
    iteratedFDeriv ℝ k (fun y ↦ ∑ l ∈ s, c l * f l y) x =
      ∑ l ∈ s, c l • iteratedFDeriv ℝ k (f l) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change iteratedFDeriv ℝ k (fun _ : V ↦ (0 : ℝ)) x = 0
    cases k with
    | zero => ext v; simp
    | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; rfl
  | @insert a s ha ih =>
    have hfa : ContDiffAt ℝ k (c a • f a) x :=
      (hf a (Finset.mem_insert_self a s)).const_smul (c a)
    have hfs : ContDiffAt ℝ k (fun y ↦ ∑ l ∈ s, c l * f l y) x :=
      ContDiffAt.sum fun l hl ↦ (hf l (Finset.mem_insert_of_mem hl)).const_smul (c l)
    have hfun : (fun y ↦ ∑ l ∈ insert a s, c l * f l y) =
        (c a • f a) + (fun y ↦ ∑ l ∈ s, c l * f l y) := by
      funext y
      exact Finset.sum_insert ha
    rw [hfun, iteratedFDeriv_add_apply hfa hfs,
      iteratedFDeriv_const_smul_apply (hf a (Finset.mem_insert_self a s)),
      ih (fun l hl ↦ hf l (Finset.mem_insert_of_mem hl)), Finset.sum_insert ha]

/-- **Arbitrary-mass determinant gap on an open ball** via single-letter phase collapse:
generalizes `mixed_carrier_nominal_gap_on_open_ball` from `mass ≤ 4` to ANY `massCap ≥ 0`
(replacing `H₂` by `massCap * H₂`). -/
theorem mixed_carrier_nominal_gap_on_open_ball_at_mass
    {Label V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {B : V → S →L[ℝ] W} {i₀ : V} (c : KernelAtlasChart B F i₀)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (β : Module.Basis J ℝ (StrongDual ℝ V))
    (u : Module.Basis J ℝ F) (o : V) (r : ℝ) (hchart : Metric.ball o r ⊆ c.domain)
    (m : Label →₀ ℤ) (φ : Label → V → ℝ) (wavelength : Label → ℝ)
    {massCap w H₂ Δ : ℝ} (hM : 0 ≤ massCap) (hw : 0 < w) (hH₂ : 0 ≤ H₂) (hΔ : 0 < Δ)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ massCap)
    (hφ : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) (Metric.ball o r))
    (hjet : ∀ z ∈ Metric.ball o r, ∀ l ∈ m.support, ‖iteratedFDeriv ℝ 2 (φ l) z‖ ≤ H₂)
    (ξ₀ : StrongDual ℝ V) (Lip : ℝ≥0) (e₀ eF : ℝ) :
    let aE := fun z : V => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l z / wavelength l : ℝ) : ℂ))
    let κE := fun z : V => (-Complex.I * (w : ℂ) * (aE z)⁻¹) • fderiv ℝ aE z
    let q₀ := Complex.ofRealCLM.comp ξ₀
    let mat (z : V) (q : V →L[ℝ] ℂ) : Matrix J J ℝ := fun s l =>
      coordinatePencilOperator j (Complex.reCLM.comp q) (c.inclusion z) (β l) (u s)
    dist (κE o) q₀ ≤ e₀ →
    (∀ z ∈ Metric.ball o r, |(mat z q₀).det - (mat o q₀).det| ≤ eF) →
    (∀ z ∈ Metric.ball o r, LipschitzOnWith Lip (fun q => (mat z q).det)
      (Metric.closedBall q₀ (e₀ + 4 * (massCap * H₂) * r))) →
    Δ + eF + (Lip : ℝ) * (e₀ + 4 * (massCap * H₂) * r) ≤ |(mat o q₀).det| →
    ∀ y (hy : y ∈ Metric.ball o r), Δ ≤ |Matrix.det (fun i l =>
      c.reading y (hchart hy) (normedMixedStressPencil j (B y) (Complex.reCLM.comp (κE y))
        (β l)) (u i))| := by
  classical
  intro aE κE q₀ mat hcenter hframe hangle hmargin
  let ψ : V → ℝ := fun z ↦ ∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) * φ l z
  let m' : Unit →₀ ℤ := Finsupp.single () 1
  let φ' : Unit → V → ℝ := fun _ ↦ ψ
  let wave' : Unit → ℝ := fun _ ↦ w
  have hsupp : m'.support = {()} := Finsupp.support_single () (one_ne_zero : (1 : ℤ) ≠ 0)
  have hm' : (∑ l ∈ m'.support, |(m' l : ℝ)|) ≤ 4 := by
    rw [hsupp, Finset.sum_singleton]
    have h1 : m' () = 1 := Finsupp.single_eq_same
    rw [h1]; norm_num
  have hfast' : ∀ l ∈ m'.support, w ≤ wave' l := fun _ _ ↦ le_rfl
  have hφ' : ∀ l ∈ m'.support, ContDiffOn ℝ ∞ (φ' l) (Metric.ball o r) := fun _ _ ↦
    ContDiffOn.sum fun l hl ↦ ContDiffOn.mul contDiffOn_const (hφ l hl)
  have hjet' : ∀ z ∈ Metric.ball o r, ∀ l ∈ m'.support,
      ‖iteratedFDeriv ℝ 2 (φ' l) z‖ ≤ massCap * H₂ := by
    intro z hz _ _
    dsimp only [φ', ψ]
    rw [iteratedFDeriv_finset_sum_mul_local m.support _ φ 2 z
      (fun l hl ↦ ((hφ l hl).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).of_le (by simp))]
    calc
      ‖∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) • iteratedFDeriv ℝ 2 (φ l) z‖
          ≤ ∑ l ∈ m.support, ‖((m l : ℝ) * (w / wavelength l)) • iteratedFDeriv ℝ 2 (φ l) z‖ :=
        norm_sum_le _ _
      _ ≤ ∑ l ∈ m.support, |(m l : ℝ)| * H₂ := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hwpos : 0 < wavelength l := hw.trans_le (hfast l hl)
        have hrat : |w / wavelength l| ≤ 1 := by
          rw [abs_of_pos (div_pos hw hwpos)]
          exact (div_le_one hwpos).mpr (hfast l hl)
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        calc
          |(m l : ℝ)| * |w / wavelength l| * ‖iteratedFDeriv ℝ 2 (φ l) z‖
              ≤ |(m l : ℝ)| * 1 * H₂ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrat (abs_nonneg _)) (hjet z hz l hl)
              (norm_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
          _ = |(m l : ℝ)| * H₂ := by ring
      _ = (∑ l ∈ m.support, |(m l : ℝ)|) * H₂ := (Finset.sum_mul _ _ _).symm
      _ ≤ massCap * H₂ := mul_le_mul_of_nonneg_right hm hH₂
  have haE : (fun z : V ↦ Complex.exp (Complex.I *
      ((∑ l ∈ m'.support, (m' l : ℝ) * φ' l z / wave' l : ℝ) : ℂ))) = aE := by
    funext z
    dsimp only [aE, φ', wave', ψ]
    rw [hsupp, Finset.sum_singleton]
    have h1 : m' () = 1 := Finsupp.single_eq_same
    rw [h1, Int.cast_one, one_mul, Finset.sum_div]
    congr 2
    apply congrArg Complex.ofReal
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hw0 : w ≠ 0 := hw.ne'
    field_simp
  have hκE (z : V) :
      (-Complex.I * (w : ℂ) *
        (Complex.exp (Complex.I * ((∑ l ∈ m'.support, (m' l : ℝ) * φ' l z / wave' l : ℝ) : ℂ)))⁻¹) •
        fderiv ℝ (fun y : V ↦ Complex.exp (Complex.I *
          ((∑ l ∈ m'.support, (m' l : ℝ) * φ' l y / wave' l : ℝ) : ℂ))) z = κE z := by
    dsimp only [κE]
    rw [haE, congrFun haE z]
  have hcenter' : dist ((-Complex.I * (w : ℂ) *
      (Complex.exp (Complex.I * ((∑ l ∈ m'.support, (m' l : ℝ) * φ' l o / wave' l : ℝ) : ℂ)))⁻¹) •
      fderiv ℝ (fun y : V ↦ Complex.exp (Complex.I *
        ((∑ l ∈ m'.support, (m' l : ℝ) * φ' l y / wave' l : ℝ) : ℂ))) o) q₀ ≤ e₀ := by
    rwa [hκE o]
  have hmain := mixed_carrier_nominal_gap_on_open_ball c j β u o r hchart m' φ' wave'
    hw (mul_nonneg hM hH₂) hΔ hfast' hm' hφ' hjet' ξ₀ Lip e₀ eF hcenter' hframe hangle hmargin
  intro y hy
  have hy' := hmain y hy
  dsimp only at hy'
  rwa [hκE y] at hy'

/-- Inflate the Hessian slot of `MaterialGridKernelCosts` by mass cap `M : ℝ≥0` while keeping
`angles`, `rowSlope`, `driftRate`, `frameRate`, and `angleRate` identically unchanged! -/
def MaterialGridKernelCosts.atMass (C : MaterialGridKernelCosts) (M : ℝ≥0) :
    MaterialGridKernelCosts :=
  { C with hessian := M * (C.hessian + 1) }

theorem MaterialGridKernelCosts.atMass_angles (C : MaterialGridKernelCosts) (M : ℝ≥0) :
    (MaterialGridKernelCosts.atMass C M).angles = C.angles := rfl

theorem MaterialGridKernelCosts.atMass_rowSlope (C : MaterialGridKernelCosts) (M : ℝ≥0) :
    (MaterialGridKernelCosts.atMass C M).rowSlope = C.rowSlope := rfl

/-- Arbitrary-mass generalization of `materialKernelChart_minor` using single-letter phase
collapse (`massCap ≥ 0`, Hessian bound `massCap * H₂`). -/
theorem materialKernelChart_minor_at_mass [DecidableEq κ] («D» : Word)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (γ : Pos) (Qbar : ℝ≥0) (o : X) (r ε H₂ Δ w massCap : ℝ)
    (hM : 0 ≤ massCap) (hε : 0 ≤ ε) (small : ε ≤ (γ : ℝ) / 2) (hH : 0 ≤ H₂) (hd : 0 < Δ)
    (hw : 0 < w) (inChart : ball o r ⊆ «D».kernel.domain)
    (anchor : o ∈ ball o r → ∀ s : S, (γ : ℝ) * ‖s‖ ≤ ‖«D».kernel.coordinates s‖ + ‖«D».B o s‖)
    (drift : ∀ y ∈ ball o r, ‖«D».B y - «D».B o‖ ≤ ε)
    (fast : ∀ l ∈ «D».label.support, w ≤ «D».wavelength l)
    (mass : (∑ l ∈ «D».label.support, |(«D».label l : ℝ)|) ≤ massCap)
    (phase : ∀ l ∈ «D».label.support, ContDiffOn ℝ ∞ («D».phase l) (ball o r))
    (hess : ∀ x ∈ ball o r, ∀ l ∈ «D».label.support, ‖iteratedFDeriv ℝ 2 («D».phase l) x‖ ≤ H₂)
    (ξ₀ : StrongDual ℝ X) (e₀ : ℝ) :
    let V := kernelColumnPrice u γ
    let t := materialPencilColumnCost j β
    let det := materialPencilDetPrice j β u γ Qbar
    let q₀ := Complex.ofRealCLM.comp ξ₀
    let L := det * Real.toNNReal (t * (V : ℝ))
    let driftCost := (det : ℝ) * t * (Qbar : ℝ) * (ε * (V : ℝ) / (γ : ℝ))
    let radius := e₀ + 4 * (massCap * H₂) * r
    let a := fun x : X ↦ Complex.exp (Complex.I * ((∑ l ∈ «D».label.support,
      («D».label l : ℝ) * «D».phase l x / «D».wavelength l : ℝ) : ℂ))
    let κ₀ := fun x ↦ (-Complex.I * (w : ℂ) * (a x)⁻¹) • fderiv ℝ a x
    let mat := fun x (v : X →L[ℝ] ℂ) ↦ (fun k l ↦ coordinatePencilOperator j (Complex.reCLM.comp v)
      («D».kernel.inclusion x) (β l) (u k) : Matrix J J ℝ)
    ‖q₀‖ + max 0 radius ≤ (Qbar : ℝ) → dist (κ₀ o) q₀ ≤ e₀ →
    Δ + driftCost + (L : ℝ) * radius ≤ |Matrix.det (mat o q₀)| →
    (∀ x ∈ ball o r, ∀ k, ‖«D».kernel.inclusion x (u k)‖ ≤ (V : ℝ)) ∧
      ∀ x ∈ ball o r, Δ ≤ «D».kernelDet j β u w x := by
  intro V t det q₀ L driftCost radius a κ₀ mat cap center reserve
  let U := ∑ l, ‖u l‖
  have pos : 0 < (γ : ℝ) - ε := by linarith only [small, γ.property]
  have lower := mixed_carrier_kernel_columns_of_row_drift «D».kernel u o r inChart γ ε γ.2 hε
    (sub_pos.mp pos) anchor drift
  have upper : U / ((γ : ℝ) - ε) ≤ V := by
    change U / ((γ : ℝ) - ε) ≤ 2 * U / (γ : ℝ)
    apply (div_le_div_iff₀ pos γ.2).2
    nlinarith only [mul_nonneg (show 0 ≤ U from Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (show 0 ≤ (γ : ℝ) - 2 * ε by linarith only [small])]
  have values (x : X) (hx : x ∈ ball o r) (k : J) : ‖«D».kernel.inclusion x (u k)‖ ≤ V :=
    (lower.1 x hx k).trans upper
  have nonneg : 0 ≤ ε * (V : ℝ) / (γ : ℝ) := div_nonneg (mul_nonneg hε V.2) γ.2.le
  let diff : ℝ≥0 := ⟨ε * (V : ℝ) / (γ : ℝ), nonneg⟩
  have motion (x : X) (hx : x ∈ ball o r) (k : J) :
      ‖«D».kernel.inclusion x (u k) - «D».kernel.inclusion o (u k)‖ ≤ (diff : ℝ) :=
    (lower.2 x hx k).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left upper hε) γ.2.le)
  have paid := (mixed_carrier_determinant_prices_of_kernel_columns j β u V V.2 Qbar).choose_spec.2
    diff o r «D».kernel.inclusion q₀ radius cap values motion
  have guard := mixed_carrier_nominal_gap_on_open_ball_at_mass «D».kernel j β u o r inChart
    «D».label «D».phase «D».wavelength hM hw hH hd fast mass phase hess ξ₀ L e₀ driftCost
    center paid.1 paid.2 reserve
  have matchPencil := (mixed_carrier_actual_pencil_coordinate «D».kernel j β u «D».label
    «D».phase «D».wavelength hw fast).2.2
  refine ⟨values, ?_⟩
  intro x hx
  have read := matchPencil x (inChart hx) (fun l hl ↦
    (contDiffOn_infty.mp (phase l hl) 2).contDiffAt (isOpen_ball.mem_nhds hx))
  exact (guard x hx).trans_eq (congrArg (fun Mat : Matrix J J ℝ ↦ |Mat.det|) read.2)

/-- **Arbitrary-mass `materialGridCarrier_measured`**:
from canonical `MaterialGridCarrierSource` using `C.atMass massCap` for the center/radius
spectral fraction, builds the `KernelAtlasChart` and proves canonical `MaterialWordPatch.Measured`
for ANY `massCap : ℝ≥0` (covering both `M = 4` and `M = 6`)! -/
theorem materialGridCarrier_measured_at_mass [Fintype «ι»] [DecidableEq «ι»] [CompactSpace M]
    [T2Space M] [DecidableEq κ] (L : Site) (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (R : MixedInverseRates) (C : MaterialGridKernelCosts) (massCap : ℝ≥0)
    (N : ℕ) (label : Row) (x Δ : ℝ) (hd : 0 < Δ) (h1 : Δ ≤ 1)
    (mass : (∑ l ∈ label.support, |(label l : ℝ)|) ≤ (massCap : ℝ))
    (scale : materialGridRadius n b ≤ ((MaterialGridKernelCosts.atMass C massCap).spectralFraction j β u R : ℝ) * Δ) :
    let center := nativeGridCenter (o i) b m
    let r := materialGridRadius n b
    let K := physicalGridSourceBody L.atlas L.center L.scale o b i m
    let rates := MaterialGridKernelCosts.rates u R
    ∀ source : MaterialGridCarrierSource (q := q) L j β u R C N i label center r x Δ,
    dist (materialGridCenterCarrier L i label x center) (Complex.ofRealCLM.comp source.nominal) ≤
      ((MaterialGridKernelCosts.atMass C massCap).spectralFraction j β u R : ℝ) * Δ →
    let B := physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M))
      source.frame source.strength
    ∃ c : KernelAtlasChart B F center, c.domain = ball center r ∧
      c.inclusion center =
        (B center).ker.subtypeL.comp source.referenceBasis.symm.toContinuousLinearEquiv.toContinuousLinearMap ∧
      (materialKernelPatch L j i center x Δ source.domain K source.frame source.strength c).Measured
        β u rates N label := by
  intro center r K rates source centerMass B
  have bp := materialGridRadius_pos n b
  have localK := physicalGridSourceBody_ball L o b i m
  let C_M := MaterialGridKernelCosts.atMass C massCap
  let err := dist (materialGridCenterCarrier L i label x center) (Complex.ofRealCLM.comp source.nominal)
  have fit := C_M.spectralFraction_spec j β u R hd h1 bp.le scale centerMass
  let map := L.G ∘ ((L.chart i).symm : X → M)
  let row := fun l ↦ normalizedNormalShapeRow L.slope map (physicalShapeColumns source.frame source.strength l)
  have compactK := (physicalGridSourceBody_spec L.atlas L.center L.scale o b i m L.smallScale).1
  obtain ⟨U, _, openU, keep, small, _, _, prices⟩ :=
    exists_material_anchor_jet_buffer source.openDomain source.readingDomain compactK
      (localK.trans ball_subset_closedBall) label (L.phase i) row source.phaseSmooth
      source.material.components (ell := 1) (Δ := 1) (P₁ := C.hessian) (R₁ := C.rowSlope)
      zero_lt_one zero_lt_one
      (by simpa only [one_mul, mul_one] using source.hessian)
      (by simpa only [one_mul, mul_one] using source.rowSlope)
  have cellU : ball center r ⊆ U := ball_subset_closedBall.trans keep
  let full : ℝ≥0 := C.rowSlope + 1
  have hrow (y : X) (hy : y ∈ ball center r) :
      (∑ a : Fin q, ‖iteratedFDeriv ℝ 1 (row a) y‖) ≤ (full : ℝ) := by
    simpa only [full, NNReal.coe_add, NNReal.coe_one, mul_one, div_one] using (prices y (cellU hy)).2
  let γ := MaterialGridKernelCosts.joint R
  let ε := materialKernelDriftFactor j * ((C.rowSlope : ℝ) + 1) * r
  have hmax : 0 < max 1 (R.rightInverse : ℝ) := zero_lt_one.trans_le (le_max_left _ _)
  have hε_nonneg : 0 ≤ ε :=
    mul_nonneg (mul_nonneg (materialKernelDriftFactor_pos j).le (by positivity)) bp.le
  have hε_small : ε ≤ (γ : ℝ) / 2 := fit.1
  have contract : (R.rightInverse : ℝ) * ε < 1 := by
    have half : max 1 (R.rightInverse : ℝ) * ((γ : ℝ) / 2) = 1 / 2 := by
      change max 1 (R.rightInverse : ℝ) * ((1 / max 1 (R.rightInverse : ℝ)) / 2) = 1 / 2
      field_simp [hmax.ne']
    have bound := mul_le_mul (le_max_right 1 (R.rightInverse : ℝ)) hε_small hε_nonneg hmax.le
    linarith only [bound, half]
  obtain ⟨c, domain, _, inc, anchor, grow⟩ :=
    source.material.exists_normalized_anchor R.rightInverse center (mem_closedBall_self bp.le)
      r bp (cellU.trans small) full hrow
      (by simpa only [full, NNReal.coe_add, NNReal.coe_one] using contract) source.referenceBasis
  refine ⟨c, domain, inc, ?_⟩
  let P := materialKernelPatch L j i center x Δ source.domain K source.frame source.strength c
  let «D» := P.cell label source.domain
  have chart : ball center r ⊆ c.domain := by rw [domain]
  let rad : ℝ := err + 4 * ((massCap : ℝ) * ((C.hessian : ℝ) + 1)) * r
  let radM : ℝ := err + 4 * ((C_M.hessian : ℝ) + 1) * r
  have hrad_le : rad ≤ radM := by
    have hcoeff : (massCap : ℝ) * ((C.hessian : ℝ) + 1) ≤ (C_M.hessian : ℝ) + 1 := by
      change (massCap : ℝ) * ((C.hessian : ℝ) + 1) ≤ ((massCap * (C.hessian + 1) : ℝ≥0) : ℝ) + 1
      simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
      linarith
    have hr4 : 0 ≤ 4 * r := by positivity
    dsimp only [rad, radM]
    nlinarith only [hcoeff, hr4]
  have hrad_one : max 0 rad ≤ 1 := max_le zero_le_one (hrad_le.trans fit.2.1)
  have hcap : ‖Complex.ofRealCLM.comp source.nominal‖ + max 0 rad ≤ (C.angles : ℝ) :=
    (add_le_add le_rfl hrad_one).trans source.angleBound
  have hreserve :
      Δ + (materialPencilDetPrice j β u γ C.angles : ℝ) * materialPencilColumnCost j β *
        (C.angles : ℝ) * (ε * (kernelColumnPrice u γ : ℝ) / (γ : ℝ)) +
      ((materialPencilDetPrice j β u γ C.angles *
        Real.toNNReal (materialPencilColumnCost j β * (kernelColumnPrice u γ : ℝ)) : ℝ≥0) : ℝ) *
        rad ≤
      |Matrix.det (fun k l ↦ coordinatePencilOperator j
        (Complex.reCLM.comp (Complex.ofRealCLM.comp source.nominal))
        («D».kernel.inclusion center) (β l) (u k))| := by
    have hspec := source.spectrum
    unfold materialGridCenterMatrix at hspec
    change 2 * Δ ≤ |Matrix.det (fun k l ↦ coordinatePencilOperator j
      (Complex.reCLM.comp (Complex.ofRealCLM.comp source.nominal))
      ((B center).ker.subtypeL.comp source.referenceBasis.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (β l) (u k))| at hspec
    rw [← inc] at hspec
    have hangle_le : (C_M.angleRate j β u R : ℝ) * rad ≤ (C_M.angleRate j β u R : ℝ) * radM :=
      mul_le_mul_of_nonneg_left hrad_le (C_M.angleRate j β u R).2
    have hfit2 : (materialPencilDetPrice j β u γ C.angles : ℝ) * materialPencilColumnCost j β *
        (C.angles : ℝ) * (ε * (kernelColumnPrice u γ : ℝ) / (γ : ℝ)) +
        (C_M.angleRate j β u R : ℝ) * radM ≤ Δ := fit.2.2
    have hsum_le : Δ + ((materialPencilDetPrice j β u γ C.angles : ℝ) * materialPencilColumnCost j β *
        (C.angles : ℝ) * (ε * (kernelColumnPrice u γ : ℝ) / (γ : ℝ)) +
        (C_M.angleRate j β u R : ℝ) * rad) ≤ 2 * Δ := by
      linarith only [hfit2, hangle_le]
    have hfinal : Δ + (materialPencilDetPrice j β u γ C.angles : ℝ) * materialPencilColumnCost j β *
        (C.angles : ℝ) * (ε * (kernelColumnPrice u γ : ℝ) / (γ : ℝ)) +
        (C_M.angleRate j β u R : ℝ) * rad ≤
        |Matrix.det (fun k l ↦ coordinatePencilOperator j
          (Complex.reCLM.comp (Complex.ofRealCLM.comp source.nominal))
          («D».kernel.inclusion center) (β l) (u k))| := by
      rw [add_assoc]
      exact hsum_le.trans hspec
    exact hfinal
  have paid := materialKernelChart_minor_at_mass «D» j β u γ C.angles center r ε
    ((C.hessian : ℝ) + 1) Δ (L.amplitude ^ x) (massCap : ℝ) massCap.2 hε_nonneg hε_small
    (by positivity) hd (Real.rpow_pos_of_pos L.positive _) chart (fun _ ↦ anchor)
    (fun y hy ↦ by
      have hg := grow y hy
      change ‖B y - B center‖ ≤ ε
      simpa only [full, NNReal.coe_add, NNReal.coe_one, ε] using hg)
    source.fastest mass (fun l hl ↦ (source.phaseSmooth l hl).mono (cellU.trans small))
    (fun y hy l hl ↦ by
      change ‖iteratedFDeriv ℝ 2 (L.phase i l) y‖ ≤ (C.hessian : ℝ) + 1
      simpa only [mul_one, div_one] using (prices y (cellU hy)).1 l hl)
    source.nominal err hcap le_rfl hreserve
  exact P.measured_atGridMask o b m β u rates N label (closedBall center r)
    (localK.trans ball_subset_closedBall)
    ((localK.trans ball_subset_closedBall).trans source.readingDomain)
    source.openDomain (localK.trans chart) hd h1 source.phaseSmooth source.phaseFirst
    source.fastest source.phaseJets source.material
    (fun y hy ↦ paid.2 y (localK hy)) (fun y hy ↦ paid.1 y (localK hy))

/-- Arbitrary-mass counterpart of `MaterialGridWordReceipt` supplying
`wordsAtMass (MaterialGridKernelCosts.rates u R).buffered massCap` for ANY `massCap : ℝ≥0`. -/
structure MaterialGridWordReceiptAtMass [Fintype «ι»] [DecidableEq «ι»] [CompactSpace M]
    [T2Space M] [DecidableEq κ] (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (C : MaterialGridKernelCosts) (massCap : ℝ≥0) (N : ℕ)
    (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ) (label : Row) (x Δ : ℝ)
    (source : MaterialGridCarrierSource L j β u R C N i label
      (nativeGridCenter (o i) b m) (materialGridRadius n b) x Δ)
    («D» : Word) : Prop where
  origin : «D».source = i
  frequency : «D».label = label
  phase : «D».phase = L.phase i
  wavelength : «D».wavelength = L.wavelength i
  registered : ({«D» with source := i, label := label, phase := L.phase i, wavelength := L.wavelength i} : Word) = «D»
  exponent : «D».exponent = x
  determinant : «D».determinant = Δ / 2
  samples : «D».samples = physicalGridSourceBody L.atlas L.center L.scale o b i m
  outer : «D».outerBody = «D».samples
  observed : «D».samples ⊆ L.obs i
  maskSupport : «D».domain ∩ tsupport ((physicalGridMask L.atlas L.center L.scale o b i m) ∘
    ((L.chart i).symm : X → M)) ⊆ «D».outerBody
  physicalSupport : (L.chart i).symm '' «D».outerBody =
    tsupport (physicalGridMask L.atlas L.center L.scale o b i m)
  solving : «D».samples ⊆ «D».domain
  buffer : ∃ pad : ℝ, 0 < pad ∧ thickening pad «D».outerBody ⊆ «D».domain
  raw : wordsAtMass (MaterialGridKernelCosts.rates u R).buffered (massCap : ℝ) j β u
    ({«D».blank with seed := 1} : Word) (L.chart i) L.G L.slope L.amplitude N
  row : «D».B = physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M))
    source.frame source.strength
  centerColumns : «D».kernel.inclusion (nativeGridCenter (o i) b m) =
    (physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M))
      source.frame source.strength (nativeGridCenter (o i) b m)).ker.subtypeL.comp
      source.referenceBasis.symm.toContinuousLinearEquiv.toContinuousLinearMap
  metric : «D».H = fun _ ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv

/-- Arbitrary-mass counterpart of `exists_materialGridWordReceipt` (works for `massCap = 4`,
`massCap = 6`, or any `2 * d₀`). -/
theorem exists_materialGridWordReceipt_at_mass [Fintype «ι»] [DecidableEq «ι»] [CompactSpace M]
    [T2Space M] [DecidableEq κ] (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (C : MaterialGridKernelCosts) (massCap : ℝ≥0) (N : ℕ)
    (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ) (label : Row) (x Δ : ℝ)
    (hd : 0 < Δ) (h1 : Δ ≤ 1)
    (mass : (∑ l ∈ label.support, |(label l : ℝ)|) ≤ (massCap : ℝ))
    (size : materialGridRadius n b ≤ ((MaterialGridKernelCosts.atMass C massCap).spectralFraction j β u R : ℝ) * Δ)
    (source : MaterialGridCarrierSource L j β u R C N i label
      (nativeGridCenter (o i) b m) (materialGridRadius n b) x Δ)
    (centerMass : dist (materialGridCenterCarrier L i label x (nativeGridCenter (o i) b m))
      (Complex.ofRealCLM.comp source.nominal) ≤
      ((MaterialGridKernelCosts.atMass C massCap).spectralFraction j β u R : ℝ) * Δ) :
    ∃ «D» : Word, MaterialGridWordReceiptAtMass L j β u R C massCap N o b i m label x Δ source «D» := by
  obtain ⟨chart, _, cols, measured⟩ :=
    materialGridCarrier_measured_at_mass L o b i m j β u R C massCap N label x Δ hd h1 mass size
      source centerMass
  let P := materialKernelPatch L j i (nativeGridCenter (o i) b m) x Δ source.domain
    (physicalGridSourceBody L.atlas L.center L.scale o b i m) source.frame source.strength chart
  obtain ⟨O, pad, _, sample, _, positive, buffer, raw⟩ :=
    MaterialWordPatch.Measured.unitBlank_at_mass measured mass
  let «D» := P.cell label O
  have cutoff := physicalGrid_mask_samples L.atlas L.center L.scale o b i m L.smallScale
    (Ω := O) raw.inChart
  exact ⟨«D», rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cutoff.2.1, cutoff.1,
    physicalGridSourceBody_inverse_image L o b i m, sample, ⟨pad, positive, buffer⟩, raw, rfl,
    cols, rfl⟩

/-- Arbitrary-degree selected material grid geometry (`d₀` arbitrary, mass cap `2 * d₀`,
using `palette : I → Finset κ` directly without `MixedPrimaryCover L V`). -/
theorem exists_carrier_selected_material_grid_geometry [Fintype «ι»] [DecidableEq «ι»]
    [CompactSpace M] [T2Space M] [DecidableEq κ] (L : Site) (o : «ι» → X) (b : Pos)
    (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (L.atlas.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (o i) b x) ⊆ box)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (R : MixedInverseRates) (C : MaterialGridKernelCosts) (N d₀ : ℕ)
    (V : Weight) (palette : (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))) → Finset κ)
    (x Δ : (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))) → Row → ℝ)
    (collar : 2 * materialGridRadius n b ≤ L.atlas.radius) :
    let I := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    let origin := fun c : I ↦ c.val.1
    let K := fun c : I ↦ physicalGridSourceBody L.atlas L.center L.scale o b (origin c) c.val.2
    let center := fun c : I ↦ nativeGridCenter (o (origin c)) b c.val.2
    let labels := fun c : I ↦ selectedReturnWordSet (palette c) (2 * d₀) (K c)
      (L.forcing V V V 0 (origin c))
    let r := materialGridRadius n b
    let M₀ : ℝ≥0 := (2 * d₀ : ℕ)
    (∀ c (l : ↥(labels c)), 0 < Δ c l ∧ Δ c l ≤ 1 ∧
      r ≤ ((MaterialGridKernelCosts.atMass C M₀).spectralFraction j β u R : ℝ) * Δ c l) →
    ∀ material : ∀ c (l : ↥(labels c)), closedBall (center c) r ⊆ L.obs (origin c) →
      MaterialGridCarrierSource L j β u R C N (origin c) l (center c) r (x c l) (Δ c l),
    (∀ c (l : ↥(labels c)) (seen : closedBall (center c) r ⊆ L.obs (origin c)),
      dist (materialGridCenterCarrier L (origin c) l (x c l) (center c))
        (Complex.ofRealCLM.comp (material c l seen).nominal) ≤
        ((MaterialGridKernelCosts.atMass C M₀).spectralFraction j β u R : ℝ) * Δ c l) →
    (∀ z, ((physicalGridPartition L.atlas L.center L.scale o b box enough).fintsupport z).card ≤
      Fintype.card «ι» * 2 ^ n) ∧
    (∀ c (_ : ↥(labels c)), closedBall (center c) r ⊆ L.obs (origin c)) ∧
    ∃ words : (c : I) → ↥(labels c) → Word,
      ∀ c (l : ↥(labels c)) (seen : closedBall (center c) r ⊆ L.obs (origin c)),
        MaterialGridWordReceiptAtMass L j β u R C M₀ N o b (origin c) c.val.2 l (x c l) (Δ c l)
          (material c l seen) (words c l) := by
  classical
  intro I origin K center labels r M₀ sizes material centerMass
  have body (c : I) (l : ↥(labels c)) : (K c).Nonempty := by
    obtain ⟨y, hy, _, _, _⟩ := (selectedReturnWordSet_spec l.property).2.2.2
    exact ⟨y, hy⟩
  have seen (c : I) (l : ↥(labels c)) : closedBall (center c) r ⊆ L.obs (origin c) :=
    physicalGrid_closedBall_observed L o b (origin c) c.val.2 (body c l) collar
  refine ⟨(physicalGridPartition_spec L.atlas L.center L.scale o b box enough).2.2.1, seen, ?_⟩
  have get (c : I) (l : ↥(labels c)) :=
    exists_materialGridWordReceipt_at_mass L j β u R C M₀ N o b (origin c) c.val.2 l (x c l) (Δ c l)
      (sizes c l).1 (sizes c l).2.1
      (by simpa only [M₀, NNReal.coe_natCast] using (selectedReturnWordSet_spec l.property).2.2.1)
      (sizes c l).2.2 (material c l (seen c l)) (centerMass c l (seen c l))
  exact ⟨fun c l ↦ (get c l).choose, fun c l _ ↦ (get c l).choose_spec⟩

end ArbitraryMassGridWords

/-! ### Section 4: End-to-end site-level grid + base-mean packet assembly -/

section EndToEndGridMeanBridges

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

/-- Canonical degree-2 (`mass ≤ 4`, `mixedUnitFees`) counterpart of
`carrierStageInput_of_prepaid_cells`, assembling a `Deg2QuadraticStageInput` directly from
`CarrierFourierCells` + slow-width `observedVelocityWindow` + `R.words` + `RemainingMeanErrors`. -/
def deg2StageInput_of_prepaid_cells [Fintype Cut] [DecidableEq «ι»] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (R : MixedInverseRates) (base : MixedStageRates) (m depth : ℕ) (V : Weight)
    (countRate loss : ℝ≥0)
    (ancestry : LocalCarrierAncestry (site.withMaterialPhases phase wave) V 2 countRate loss)
    (G : CarrierFourierCells (M := M) (n := n) (Cut := Cut) (S := S) (F := F) (q := q)
      (site.withMaterialPhases phase wave) V 2)
    (cut primary : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ) :
    let L := site.withMaterialPhases phase wave
    let order := m + 3 + depth
    let rate := foldedPhysicalSeedRate j order 1 cut primary primary primary 0
    let c := rate.stageRates base τ
    let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
    (∀ a, R.words j β basis
      ({(G.rawWords site phase wave V 2 a).blank with seed := 1} : Word)
      (L.chart (G.rawWords site phase wave V 2 a).source) L.G L.slope L.amplitude order) →
    (∀ a y, y ∈ (G.rawWords site phase wave V 2 a).domain →
      y ∉ (G.rawWords site phase wave V 2 a).outerBody → G.maskAt site phase wave V 2 a y = 0) →
    (∀ a z, z ∈ (G.rawWords site phase wave V 2 a).samples ∩
        tsupport (G.maskAt site phase wave V 2 a) →
      L.observedVelocityWindow V (G.rawWords site phase wave V 2 a).source order
        ⟨Real.sqrt (L.amplitude ^ (G.rawWords site phase wave V 2 a).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩ primary τ 0 z) →
    (∀ a z, z ∈ (G.rawWords site phase wave V 2 a).samples ∩
        tsupport (G.maskAt site phase wave V 2 a) →
      ∃ (patchM : Set X) (cutoffFee : ℝ), IsOpen patchM ∧ z ∈ patchM ∧
        ForcingJet order
          ⟨Real.sqrt (L.amplitude ^ (G.rawWords site phase wave V 2 a).exponent),
            Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
          patchM {z} (G.maskAt site phase wave V 2 a) cutoffFee ∧
        cut.Pays L.amplitude L.δ τ 0 cutoffFee) →
    (∀ a, (L.chart (G.rawWords site phase wave V 2 a).source).symm ''
        (G.rawWords site phase wave V 2 a).outerBody ⊆
      L.window (G.rawWords site phase wave V 2 a).source) →
    (∀ a, let w := L.amplitude ^ (G.rawWords site phase wave V 2 a).exponent
      L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (G.rawWords site phase wave V 2 a).determinant ∧
      L.δ ^ (1 / 2 : ℝ) ≤ base.determinant * (G.rawWords site phase wave V 2 a).determinant ∧
      w / (Real.sqrt w * (G.rawWords site phase wave V 2 a).determinant) ≤
        base.determinant * L.amplitude ^ base.gap) →
    3 ≤ base.gap * ((depth + 1 : ℕ) : ℝ) →
    fees.1 * ((base.determinant : ℝ) * L.amplitude ^ base.gap) ≤ 1 →
    base.cutLoss + (4 : ℝ) * loss + (rate.loss : ℝ) * τ ≤ 1 / 40 →
    (∀ b z, z ∈ L.obs b →
      (((activeIntegerPacketModes L.chart
          (fun a ↦ (G.rawWords site phase wave V 2 a).source)
          (fun a ↦ (G.rawWords site phase wave V 2 a).outerBody) b z).image
          (mixedGridCell (G.labels site phase wave V 2))).card : ℝ) ≤
        (base.cut : ℝ) * L.amplitude ^ (-base.cutLoss)) →
    ∀ (meanCount : ℕ) (summands : Fin meanCount → QuarticMeanField n M)
      (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ),
    (∀ b z, z ∈ L.obs b →
      meanObservationPrice ((finiteNormalMean Finset.univ summands).field ∘ ((L.chart b).symm : X → M))
        z m L.δ ≤ meanValue b z) →
    G.RemainingMeanErrors site phase wave V 2 j depth m fees.1 fees.2
      (L.transition m) L.δ meanValue meanError L.slope Finset.univ summands →
    (∀ b z, z ∈ L.obs b → (Real.sqrt L.amplitude) ^ 2 * meanValue b z ≤
      base.meanMovement * (L.amplitude ^ ((2 : ℝ) / 2 - 1 / 40) * L.δ ^ (-3 * (1 : ℝ) / 2))) →
    (∀ b z, z ∈ L.obs b → ∀ k ≤ m, (Real.sqrt L.amplitude) ^ 2 * meanError b z k ≤
      base.meanError * L.amplitude ^ (2 + 1 / 8 : ℝ)) →
    Deg2QuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth V countRate loss ancestry := by
  intro L order rate c fees shape off hwin hmask inWindow band depthGain smallGain reserve
    outerCuts meanCount summands meanValue meanError meanPos remaining meanMove meanLast
  let W := G.prepaidWords site phase wave V 2 j order cut primary τ
  have raw (a : Fin (G.slots site phase wave V 2)) :
      R.words j β basis (W a) (L.chart (W a).source) L.G L.slope L.amplitude order :=
    (prepaidMaterialCell_rawAtMass_of_observedVelocityWindow j β basis
      (G.rawWords site phase wave V 2 a) L R 4 V order
      (G.maskAt site phase wave V 2 a) cut primary τ hτ (RawAtMass.ofRaw le_rfl (shape a))
      (off a) (band a).2.1 (hwin a) (hmask a)).toRaw le_rfl
  have subOuter (a : Fin (G.slots site phase wave V 2)) : (W a).body ⊆ (W a).outerBody :=
    mixedWordBody_subset (W a).forcing (raw a).compact.isClosed (raw a).input.2.2.1
  refine ⟨G.slots site phase wave V 2, W, mixedGridCell (G.labels site phase wave V 2),
    mixedGridWord_unique L (G.labels site phase wave V 2) G.origin G.geometry,
    G.maskAt site phase wave V 2, ?_, raw, inWindow, band, depthGain, smallGain, reserve, ?_, ?_,
    meanCount, summands, meanValue, meanError, meanPos,
    G.fourierMeanErrorBounds site phase wave V 2 j order cut primary τ depth m fees.1 fees.2
      (L.transition m) L.δ meanValue meanError L.slope Finset.univ summands remaining,
    meanMove, meanLast⟩
  · intro b a
    exact (G.rawWords site phase wave V 2 a).prepaidMaterialCell_reads j site phase wave V V V 0 order
      (G.maskAt site phase wave V 2 a) cut primary primary primary τ (shape a).inChart b
  · intro a
    exact ((G.rawWords site phase wave V 2 a).prepaidMaterialCell_seed_value j L V V V 0 order
      (G.maskAt site phase wave V 2 a) cut primary primary primary τ base).le
  · intro b z hz
    have hle : (((activeIntegerPacketModes L.chart (fun a ↦ (W a).source) (fun a ↦ (W a).body) b z).image
          (mixedGridCell (G.labels site phase wave V 2))).card : ℝ) ≤
        (((activeIntegerPacketModes L.chart
          (fun a ↦ (G.rawWords site phase wave V 2 a).source)
          (fun a ↦ (G.rawWords site phase wave V 2 a).outerBody) b z).image
          (mixedGridCell (G.labels site phase wave V 2))).card : ℝ) := by
      exact_mod_cast activeIntegerPacketModes_image_mono L.chart
        (fun a ↦ (G.rawWords site phase wave V 2 a).source)
        (fun a ↦ (W a).body) (fun a ↦ (G.rawWords site phase wave V 2 a).outerBody)
        subOuter (mixedGridCell (G.labels site phase wave V 2)) b z
    exact hle.trans (outerCuts b z hz)

/-- Assemble `CarrierQuadraticStageInput` at arbitrary degree `d₀` directly from
`CarrierFourierCells` + `BaseMeanPacket` + unit-blank `wordsAtMass` + slow-width velocity windows. -/
def carrierStageInput_of_cells_and_meanPacket [Fintype Cut] [DecidableEq «ι»] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (R : MixedInverseRates) (base : MixedStageRates) (m depth d₀ : ℕ) (V : Weight)
    (countRate loss : ℝ≥0)
    (ancestry : LocalCarrierAncestry (site.withMaterialPhases phase wave) V d₀ countRate loss)
    (G : CarrierFourierCells (M := M) (n := n) (Cut := Cut) (S := S) (F := F) (q := q)
      (site.withMaterialPhases phase wave) V d₀)
    (cut primary : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (meanP : BaseMeanPacket (site.withMaterialPhases phase wave) m
      (fun b u v z ↦ (mixedChartLift (site.withMaterialPhases phase wave) V V V 0).formalMean
        b ((site.withMaterialPhases phase wave).chart b) u v z)
      (base.meanMovement : ℝ) (base.meanError : ℝ)) :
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
    CarrierQuadraticStageInput (M := M) (Cut := Cut) (q := q) j β basis L R c m depth d₀ V countRate loss ancestry := by
  intro L order rate c fees shape off hwin hmask inWindow band depthGain smallGain reserve outerCuts
  exact carrierStageInput_of_prepaid_cells j β basis site phase wave R base m depth d₀ V
    countRate loss ancestry G cut primary τ hτ shape off hwin hmask inWindow band depthGain
    smallGain reserve outerCuts meanP.count meanP.summands meanP.meanValue meanP.meanError
    meanP.meanPos (meanP.toRemainingMeanErrors site phase wave V d₀ G j depth m fees.1 fees.2 (L.transition m))
    meanP.meanMove meanP.meanLast

/-- **Bridge A End-to-End (Degree `≤ 2`, `mass ≤ 4`, canonical `R.buffered.words` & `mixedUnitFees`)**:
from `MaterialWordPatch.Measured` on `displacedPair U B y`'s selected degree-`≤ 4` grid words,
slow-width `observedVelocityWindow` for `U, B`, and 3 base-pair `BaseMeanPacket`s (`UU`, `UB`, `BB`),
automatically builds `Deg2QuadraticStageInput` and concludes
`QuarticComponentSolve 1 (quadSource L.demand (U.weight.field + y • B.weight.field)) 5 univ`! -/
theorem quadratic_solve_of_displacedPair_material_grid [Fintype Cut] [DecidableEq «ι»] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (R : MixedInverseRates) (base : MixedStageRates) (m depth : ℕ)
    (U B : Weight) (y : ℝ)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (priorB : (site.withMaterialPhases phase wave).uses B
      ((site.withMaterialPhases phase wave).forcing U U U 0))
    (hy : |y| ≤ 2 * (site.withMaterialPhases phase wave).δ ^ (3 / 2 : ℝ))
    (origin : Cut → «ι») (palette : Cut → Finset κ) (window : Cut → Set X)
    («π» : SmoothPartitionOfUnity Cut IM M univ)
    (patch : ∀ c : Cut, Row → MaterialWordPatch (site.withMaterialPhases phase wave) j (origin c) F q)
    (cut r₀ r₁ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    {M₀ E₀ M₁ E₁ M₂ E₂ : ℝ} (hM₁ : 0 ≤ M₁) (hE₁ : 0 ≤ E₁) (hM₂ : 0 ≤ M₂) (hE₂ : 0 ≤ E₂)
    (hM_fit : M₀ + 2 * M₁ + 4 * M₂ ≤ (base.meanMovement : ℝ))
    (hE_fit : E₀ + 2 * E₁ + 4 * E₂ ≤ (base.meanError : ℝ))
    (P_UU : BaseMeanPacket (site.withMaterialPhases phase wave) m
      (fun b u v z ↦ (mixedChartLift (site.withMaterialPhases phase wave) U U U 0).formalMean
        b ((site.withMaterialPhases phase wave).chart b) u v z) M₀ E₀)
    (P_UB : BaseMeanPacket (site.withMaterialPhases phase wave) m
      (fun b u v z ↦ (mixedChartLift (site.withMaterialPhases phase wave) U B U 1).formalMean
        b ((site.withMaterialPhases phase wave).chart b) u v z)
      (M₁ * (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ))
      (E₁ * (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ)))
    (P_BB : BaseMeanPacket (site.withMaterialPhases phase wave) m
      (fun b u v z ↦ -pairGramMean (site.withMaterialPhases phase wave) B B b u v z)
      (M₂ * (site.withMaterialPhases phase wave).δ ^ (-3 : ℝ))
      (E₂ * (site.withMaterialPhases phase wave).δ ^ (-3 : ℝ))) :
    let L := site.withMaterialPhases phase wave
    let V := displacedPair U B y
    let order := m + 3 + depth
    let primary := displacedPairSeedRate r₀ r₁
    let rate := foldedPhysicalSeedRate j order 1 cut primary primary primary 0
    let c := rate.stageRates base τ
    let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R.buffered m depth
    let selected := fun c ↦ selectedReturnWordSet (palette c) 4 (window c) (L.forcing V V V 0 (origin c))
    (∀ c, CarrierAncestryAt L U 1 (origin c) (window c) (palette c)) →
    (∀ c, IsOpen (window c)) →
    (∀ c, window c ⊆ (L.chart (origin c)).target) →
    (∀ c x, «π» c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ window c) →
    (∀ c l, l ∈ selected c → (patch c l).Measured β basis R order l) →
    (∀ c l, l ∈ selected c → window c ⊆ (patch c l).samples) →
    (∀ c l, l ∈ selected c → ∀ z ∈ (patch c l).domain, z ∉ (patch c l).body →
      «π» c ((L.chart (origin c)).symm z) = 0) →
    (∀ c l, l ∈ selected c → ∀ z ∈ (patch c l).samples ∩
        tsupport (fun z ↦ «π» c ((L.chart (origin c)).symm z)),
      L.observedVelocityWindow U (origin c) order
        ⟨Real.sqrt (L.amplitude ^ (patch c l).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩ r₀ τ 0 z ∧
      L.observedVelocityWindow B (origin c) order
        ⟨Real.sqrt (L.amplitude ^ (patch c l).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩ r₁ τ 1 z) →
    (∀ c l, l ∈ selected c → ∀ z ∈ (patch c l).samples ∩
        tsupport (fun z ↦ «π» c ((L.chart (origin c)).symm z)),
      ∃ (patchM : Set X) (cutoffFee : ℝ), IsOpen patchM ∧ z ∈ patchM ∧
        ForcingJet order
          ⟨Real.sqrt (L.amplitude ^ (patch c l).exponent),
            Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
          patchM {z} (fun z ↦ «π» c ((L.chart (origin c)).symm z)) cutoffFee ∧
        cut.Pays L.amplitude L.δ τ 0 cutoffFee) →
    (∀ c l, l ∈ selected c → (L.chart (origin c)).symm '' (patch c l).body ⊆ L.window (origin c)) →
    (∀ c l, l ∈ selected c → let w := L.amplitude ^ (patch c l).exponent
      L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (patch c l).determinant / 2 ∧
      L.δ ^ (1 / 2 : ℝ) ≤ base.determinant * ((patch c l).determinant / 2) ∧
      w / (Real.sqrt w * ((patch c l).determinant / 2)) ≤
        base.determinant * L.amplitude ^ base.gap) →
    3 ≤ base.gap * ((depth + 1 : ℕ) : ℝ) →
    fees.1 * ((base.determinant : ℝ) * L.amplitude ^ base.gap) ≤ 1 →
    (∀ b z, z ∈ L.obs b →
      (((activeIntegerPacketModes L.chart
          (fun a : Fin (Fintype.card (MixedGridEntries selected)) ↦ origin (mixedGridCell selected a))
          (fun a : Fin (Fintype.card (MixedGridEntries selected)) ↦
            (patch (mixedGridCell selected a) (mixedGridLabel selected a)).body) b z).image
          (mixedGridCell selected)).card : ℝ) ≤ (base.cut : ℝ) * L.amplitude ^ (-base.cutLoss)) →
    ∀ {loss₀ disc : ℝ}, 0 ≤ disc →
    c.cutLoss + (4 : ℝ) * cover.loss + c.seedLoss ≤ loss₀ →
    loss₀ + disc ≤ 1 / 40 →
    (let bill := mixedChainPrices (q := q) j β basis L R.buffered c m depth 4 cover.countRate;
      bill.1 * L.amplitude ^ disc ≤ 1 ∧ bill.2 * L.amplitude ^ disc ≤ 1) →
    (base.meanMovement : ℝ) ≤ 4 → (base.meanError : ℝ) ≤ 4 →
    QuarticComponentSolve L.chart L.obs 1
      (quadSource L.demand (U.weight.field + y • B.weight.field))
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 univ := by
  intro L V order primary rate c fees selected hancU hopenW hsubW hcov hmeas hwinIn hoff hvelUB
    hmask hinWin hband hdepth hsmall houter loss₀ disc hdisc_nn hres hsum hdisc hmM hmE
  obtain ⟨domain, buffer, hbuf, hraw⟩ :=
    exists_deg2_materialGrid_unitBlanks L j β basis R order origin palette window V patch hmeas hwinIn
  let geom := fun c l ↦ (patch c l).cell l (domain c l)
  have hancB (c₀ : Cut) : CarrierAncestryAt L B 2 (origin c₀) (window c₀) (palette c₀) :=
    fun w hw a active ↦ grid_returned_label L B U U U 0 (palette c₀) (origin c₀) (window c₀)
      (priorB (origin c₀) (window c₀) (hopenW c₀) (hsubW c₀))
      (hancU c₀).velocityWords (fun bad ↦ by omega) (fun bad ↦ by omega) w hw a active
  let G : CarrierFourierCells (M := M) (n := n) (Cut := Cut) (S := S) (F := F) (q := q) L V 2 :=
    ⟨origin, palette, window, «π», geom,
      fun c₀ ↦ carrierAncestry_displacedPair y (hancU c₀) (hancB c₀), hcov,
      fun c₀ l hl ↦ (hbuf c₀ l hl).2.2.1⟩
  have hancV : LocalCarrierAncestry L V 2 cover.countRate cover.loss :=
    localCarrierAncestry_displacedPair L U B y cover priorB
  have hmeanP : BaseMeanPacket L m
      (fun b u v z ↦ (mixedChartLift L V V V 0).formalMean b (L.chart b) u v z)
      (base.meanMovement : ℝ) (base.meanError : ℝ) :=
    (displacedPair_meanPacket L m U B y hy hM₁ hE₁ hM₂ hE₂ P_UU P_UB P_BB).congrEnlarge
      (fun _ _ _ _ ↦ rfl) hM_fit hE_fit
  have hres40 : base.cutLoss + (4 : ℝ) * cover.loss + (rate.loss : ℝ) * τ ≤ 1 / 40 := by
    have h1 : base.cutLoss + (4 : ℝ) * cover.loss + (rate.loss : ℝ) * τ ≤ loss₀ := hres
    linarith only [h1, hsum, hdisc_nn]
  let S₀ := deg2StageInput_of_prepaid_cells j β basis site phase wave R.buffered base m depth V
    cover.countRate cover.loss hancV G cut primary τ hτ hraw
    (fun a z hz hout ↦ by
      let c₀ := mixedGridCell selected a
      let l₀ := mixedGridLabel selected a
      have hit : l₀ ∈ selected c₀ := (mixedGridIndex selected a).2.property
      exact hoff c₀ l₀ hit z ((hbuf c₀ l₀ hit).2.2.2 hz) hout)
    (fun a z hz ↦ by
      let c₀ := mixedGridCell selected a
      let l₀ := mixedGridLabel selected a
      have hit : l₀ ∈ selected c₀ := (mixedGridIndex selected a).2.property
      obtain ⟨hU, hB⟩ := hvelUB c₀ l₀ hit z hz
      exact displacedPair_observedVelocityWindow L U B (origin c₀) order
        ⟨Real.sqrt (L.amplitude ^ (patch c₀ l₀).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩ r₀ r₁ τ hτ z hy hU hB)
    (fun a z hz ↦ by
      let c₀ := mixedGridCell selected a
      let l₀ := mixedGridLabel selected a
      have hit : l₀ ∈ selected c₀ := (mixedGridIndex selected a).2.property
      exact hmask c₀ l₀ hit z hz)
    (fun a ↦ by
      let c₀ := mixedGridCell selected a
      let l₀ := mixedGridLabel selected a
      have hit : l₀ ∈ selected c₀ := (mixedGridIndex selected a).2.property
      exact hinWin c₀ l₀ hit)
    (fun a ↦ by
      let c₀ := mixedGridCell selected a
      let l₀ := mixedGridLabel selected a
      have hit : l₀ ∈ selected c₀ := (mixedGridIndex selected a).2.property
      exact hband c₀ l₀ hit)
    hdepth hsmall hres40 houter hmeanP.count hmeanP.summands hmeanP.meanValue hmeanP.meanError
    hmeanP.meanPos
    (hmeanP.toRemainingMeanErrors site phase wave V 2 G j depth m fees.1 fees.2 (L.transition m))
    hmeanP.meanMove hmeanP.meanLast
  have hsolve := S₀.componentSolve hres hsum hdisc hmM hmE
  rwa [displacedPair_field] at hsolve

/-- **Single-Wing Degree-3 Solver (`d₀ = 3`, `mass ≤ 6`)**:
from `MaterialWordPatch.Measured` on `displacedModes U B C x y`'s selected degree-`≤ 6` grid words,
slow-width `observedVelocityWindow` for `U, B, C`, and the 6 base-pair `BaseMeanPacket`s
(`UU`, `UB`, `UC`, `BB`, `BC`, `CC`), builds `CarrierQuadraticStageInput` (via `highMassUnitFees`
at mass cap `6`) and concludes
`QuarticComponentSolve 1 (quadSource L.demand (U.weight.field + x • C.weight.field + y • B.weight.field)) 5 univ`. -/
theorem quadratic_solve_of_displacedModes_material_grid [Fintype Cut] [DecidableEq «ι»] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (R : MixedInverseRates) (base : MixedStageRates) (m depth : ℕ)
    (U B C : Weight) {t x y : ℝ}
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (priorB : (site.withMaterialPhases phase wave).uses B
      ((site.withMaterialPhases phase wave).forcing U U U 0))
    (priorC : (site.withMaterialPhases phase wave).uses C
      ((site.withMaterialPhases phase wave).forcing U B U 1))
    (ht : 0 < t) (ht_le : t ≤ (site.withMaterialPhases phase wave).δ ^ 3) (side : Wing t x y)
    (origin : Cut → «ι») (palette : Cut → Finset κ) (window : Cut → Set X)
    («π» : SmoothPartitionOfUnity Cut IM M univ)
    (patch : ∀ c : Cut, Row → MaterialWordPatch (site.withMaterialPhases phase wave) j (origin c) F q)
    (cut r₀ r₁ r₂ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    {M_UU E_UU M_UB E_UB M_UC E_UC M_BB E_BB M_BC E_BC M_CC E_CC : ℝ}
    (hM_UB : 0 ≤ M_UB) (hE_UB : 0 ≤ E_UB) (hM_UC : 0 ≤ M_UC) (hE_UC : 0 ≤ E_UC)
    (hM_BB : 0 ≤ M_BB) (hE_BB : 0 ≤ E_BB) (hM_BC : 0 ≤ M_BC) (hE_BC : 0 ≤ E_BC)
    (hM_CC : 0 ≤ M_CC) (hE_CC : 0 ≤ E_CC)
    (hM_fit : M_UU + 2 * M_UB + 2 * M_UC + 4 * M_BB + 4 * M_BC + 4 * M_CC ≤ (base.meanMovement : ℝ))
    (hE_fit : E_UU + 2 * E_UB + 2 * E_UC + 4 * E_BB + 4 * E_BC + 4 * E_CC ≤ (base.meanError : ℝ))
    (P_UU : BaseMeanPacket (site.withMaterialPhases phase wave) m
      (fun b u v z ↦ (mixedChartLift (site.withMaterialPhases phase wave) U U U 0).formalMean
        b ((site.withMaterialPhases phase wave).chart b) u v z) M_UU E_UU)
    (P_UB : BaseMeanPacket (site.withMaterialPhases phase wave) m
      (fun b u v z ↦ (mixedChartLift (site.withMaterialPhases phase wave) U B U 1).formalMean
        b ((site.withMaterialPhases phase wave).chart b) u v z)
      (M_UB * (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ))
      (E_UB * (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ)))
    (P_UC : BaseMeanPacket (site.withMaterialPhases phase wave) m
      (fun b u v z ↦ -(pairGramMean (site.withMaterialPhases phase wave) U C b u v z +
        pairGramMean (site.withMaterialPhases phase wave) C U b u v z))
      (M_UC * (site.withMaterialPhases phase wave).δ ^ (-3 : ℝ))
      (E_UC * (site.withMaterialPhases phase wave).δ ^ (-3 : ℝ)))
    (P_BB : BaseMeanPacket (site.withMaterialPhases phase wave) m
      (fun b u v z ↦ -pairGramMean (site.withMaterialPhases phase wave) B B b u v z)
      (M_BB * (site.withMaterialPhases phase wave).δ ^ (-3 : ℝ))
      (E_BB * (site.withMaterialPhases phase wave).δ ^ (-3 : ℝ)))
    (P_BC : BaseMeanPacket (site.withMaterialPhases phase wave) m
      (fun b u v z ↦ -(pairGramMean (site.withMaterialPhases phase wave) B C b u v z +
        pairGramMean (site.withMaterialPhases phase wave) C B b u v z))
      (M_BC * (site.withMaterialPhases phase wave).δ ^ (-9 / 2 : ℝ))
      (E_BC * (site.withMaterialPhases phase wave).δ ^ (-9 / 2 : ℝ)))
    (P_CC : BaseMeanPacket (site.withMaterialPhases phase wave) m
      (fun b u v z ↦ -pairGramMean (site.withMaterialPhases phase wave) C C b u v z)
      (M_CC * (site.withMaterialPhases phase wave).δ ^ (-6 : ℝ))
      (E_CC * (site.withMaterialPhases phase wave).δ ^ (-6 : ℝ))) :
    let L := site.withMaterialPhases phase wave
    let V := displacedModes U B C x y
    let order := m + 3 + depth
    let primary := displacedSeedRate r₀ r₁ r₂
    let rate := foldedPhysicalSeedRate j order 1 cut primary primary primary 0
    let c := rate.stageRates base τ
    let fees := highMassUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis R.buffered ((2 * 3 : ℕ) : ℝ) (Nat.cast_nonneg _) m depth
    let selected := fun c ↦ selectedReturnWordSet (palette c) 6 (window c) (L.forcing V V V 0 (origin c))
    (∀ c, CarrierAncestryAt L U 1 (origin c) (window c) (palette c)) →
    (∀ c, IsOpen (window c)) →
    (∀ c, window c ⊆ (L.chart (origin c)).target) →
    (∀ c x, «π» c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ window c) →
    (∀ c l, l ∈ selected c → (patch c l).Measured β basis R order l) →
    (∀ c l, l ∈ selected c → window c ⊆ (patch c l).samples) →
    (∀ c l, l ∈ selected c → ∀ z ∈ (patch c l).domain, z ∉ (patch c l).body →
      «π» c ((L.chart (origin c)).symm z) = 0) →
    (∀ c l, l ∈ selected c → ∀ z ∈ (patch c l).samples ∩
        tsupport (fun z ↦ «π» c ((L.chart (origin c)).symm z)),
      L.observedVelocityWindow U (origin c) order
        ⟨Real.sqrt (L.amplitude ^ (patch c l).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩ r₀ τ 0 z ∧
      L.observedVelocityWindow B (origin c) order
        ⟨Real.sqrt (L.amplitude ^ (patch c l).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩ r₁ τ 1 z ∧
      L.observedVelocityWindow C (origin c) order
        ⟨Real.sqrt (L.amplitude ^ (patch c l).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩ r₂ τ 2 z) →
    (∀ c l, l ∈ selected c → ∀ z ∈ (patch c l).samples ∩
        tsupport (fun z ↦ «π» c ((L.chart (origin c)).symm z)),
      ∃ (patchM : Set X) (cutoffFee : ℝ), IsOpen patchM ∧ z ∈ patchM ∧
        ForcingJet order
          ⟨Real.sqrt (L.amplitude ^ (patch c l).exponent),
            Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
          patchM {z} (fun z ↦ «π» c ((L.chart (origin c)).symm z)) cutoffFee ∧
        cut.Pays L.amplitude L.δ τ 0 cutoffFee) →
    (∀ c l, l ∈ selected c → (L.chart (origin c)).symm '' (patch c l).body ⊆ L.window (origin c)) →
    (∀ c l, l ∈ selected c → let w := L.amplitude ^ (patch c l).exponent
      L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (patch c l).determinant / 2 ∧
      L.δ ^ (1 / 2 : ℝ) ≤ base.determinant * ((patch c l).determinant / 2) ∧
      w / (Real.sqrt w * ((patch c l).determinant / 2)) ≤
        base.determinant * L.amplitude ^ base.gap) →
    3 ≤ base.gap * ((depth + 1 : ℕ) : ℝ) →
    fees.1 * ((base.determinant : ℝ) * L.amplitude ^ base.gap) ≤ 1 →
    (∀ b z, z ∈ L.obs b →
      (((activeIntegerPacketModes L.chart
          (fun a : Fin (Fintype.card (MixedGridEntries selected)) ↦ origin (mixedGridCell selected a))
          (fun a : Fin (Fintype.card (MixedGridEntries selected)) ↦
            (patch (mixedGridCell selected a) (mixedGridLabel selected a)).body) b z).image
          (mixedGridCell selected)).card : ℝ) ≤ (base.cut : ℝ) * L.amplitude ^ (-base.cutLoss)) →
    ∀ {loss₀ disc : ℝ}, 0 ≤ disc →
    c.cutLoss + (6 : ℝ) * cover.loss + c.seedLoss ≤ loss₀ →
    loss₀ + disc ≤ 1 / 40 →
    (let bill := carrierChainPrices (q := q) j β basis L R.buffered c m depth 3 cover.countRate;
      bill.1 * L.amplitude ^ disc ≤ 1 ∧ bill.2 * L.amplitude ^ disc ≤ 1) →
    (base.meanMovement : ℝ) ≤ 4 → (base.meanError : ℝ) ≤ 4 →
    QuarticComponentSolve L.chart L.obs 1
      (quadSource L.demand (U.weight.field + x • C.weight.field + y • B.weight.field))
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 univ := by
  intro L V order primary rate c fees selected hancU hopenW hsubW hcov hmeas hwinIn hoff hvelUBC
    hmask hinWin hband hdepth hsmall houter loss₀ disc hdisc_nn hres hsum hdisc hmM hmE
  obtain ⟨domain, buffer, hbuf, hraw⟩ :=
    exists_carrier_materialGrid_unitBlanks L j β basis R order 3 origin palette window V patch hmeas hwinIn
  let geom := fun c l ↦ (patch c l).cell l (domain c l)
  have hancB (c₀ : Cut) : CarrierAncestryAt L B 2 (origin c₀) (window c₀) (palette c₀) :=
    fun w hw a active ↦ grid_returned_label L B U U U 0 (palette c₀) (origin c₀) (window c₀)
      (priorB (origin c₀) (window c₀) (hopenW c₀) (hsubW c₀))
      (hancU c₀).velocityWords (fun bad ↦ by omega) (fun bad ↦ by omega) w hw a active
  have hancC (c₀ : Cut) : CarrierAncestryAt L C 3 (origin c₀) (window c₀) (palette c₀) :=
    fun w hw a active ↦ grid_returned_label L C U B U 1 (palette c₀) (origin c₀) (window c₀)
      (priorC (origin c₀) (window c₀) (hopenW c₀) (hsubW c₀))
      (hancU c₀).velocityWords (fun _ ↦ (hancB c₀).velocityWords) (fun bad ↦ by omega) w hw a active
  let G : CarrierFourierCells (M := M) (n := n) (Cut := Cut) (S := S) (F := F) (q := q) L V 3 :=
    ⟨origin, palette, window, «π», geom,
      fun c₀ ↦ carrierAncestry_displacedModes x y (hancU c₀) (hancB c₀) (hancC c₀), hcov,
      fun c₀ l hl ↦ (hbuf c₀ l hl).2.2.1⟩
  have hancV : LocalCarrierAncestry L V 3 cover.countRate cover.loss :=
    localCarrierAncestry_displacedModes L U B C x y cover priorB priorC
  have hmeanP : BaseMeanPacket L m
      (fun b u v z ↦ (mixedChartLift L V V V 0).formalMean b (L.chart b) u v z)
      (base.meanMovement : ℝ) (base.meanError : ℝ) :=
    (displacedModes_meanPacket L m U B C ht ht_le side hM_UB hE_UB hM_UC hE_UC hM_BB hE_BB
      hM_BC hE_BC hM_CC hE_CC P_UU P_UB P_UC P_BB P_BC P_CC).congrEnlarge
      (fun _ _ _ _ ↦ rfl) hM_fit hE_fit
  have hres6 : c.cutLoss + ((2 * 3 : ℕ) : ℝ) * cover.loss + c.seedLoss ≤ loss₀ := by
    simpa only [show ((2 * 3 : ℕ) : ℝ) = (6 : ℝ) by norm_num] using hres
  have hres40 : base.cutLoss + ((2 * 3 : ℕ) : ℝ) * cover.loss + (rate.loss : ℝ) * τ ≤ 1 / 40 := by
    have h1 : base.cutLoss + ((2 * 3 : ℕ) : ℝ) * cover.loss + (rate.loss : ℝ) * τ ≤ loss₀ := hres6
    exact h1.trans (by linarith only [hsum, hdisc_nn])
  let S₀ := carrierStageInput_of_cells_and_meanPacket j β basis site phase wave R.buffered base
    m depth 3 V cover.countRate cover.loss hancV G cut primary τ hτ hmeanP hraw
    (fun a z hz hout ↦ by
      let c₀ := mixedGridCell selected a
      let l₀ := mixedGridLabel selected a
      have hit : l₀ ∈ selected c₀ := (mixedGridIndex selected a).2.property
      exact hoff c₀ l₀ hit z ((hbuf c₀ l₀ hit).2.2.2 hz) hout)
    (fun a z hz ↦ by
      let c₀ := mixedGridCell selected a
      let l₀ := mixedGridLabel selected a
      have hit : l₀ ∈ selected c₀ := (mixedGridIndex selected a).2.property
      obtain ⟨hU, hB, hC⟩ := hvelUBC c₀ l₀ hit z hz
      exact displacedModes_observedVelocityWindow L U B C (origin c₀) order
        ⟨Real.sqrt (L.amplitude ^ (patch c₀ l₀).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩ r₀ r₁ r₂ τ hτ z ht ht_le side
        hU hB hC)
    (fun a z hz ↦ by
      let c₀ := mixedGridCell selected a
      let l₀ := mixedGridLabel selected a
      have hit : l₀ ∈ selected c₀ := (mixedGridIndex selected a).2.property
      exact hmask c₀ l₀ hit z hz)
    (fun a ↦ by
      let c₀ := mixedGridCell selected a
      let l₀ := mixedGridLabel selected a
      have hit : l₀ ∈ selected c₀ := (mixedGridIndex selected a).2.property
      exact hinWin c₀ l₀ hit)
    (fun a ↦ by
      let c₀ := mixedGridCell selected a
      let l₀ := mixedGridLabel selected a
      have hit : l₀ ∈ selected c₀ := (mixedGridIndex selected a).2.property
      exact hband c₀ l₀ hit)
    hdepth hsmall hres40 houter
  have hsolve := S₀.componentSolve hres6 hsum hdisc hmM hmE
  rwa [displacedModes_field] at hsolve

end EndToEndGridMeanBridges

section ReachedPacketClosure

universe u v
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  {idx : Type v} [Fintype idx] [DecidableEq idx] {κ : Type*} [DecidableEq κ]
  {J S F Cut : Type*} [Fintype Cut] [DecidableEq Cut] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M

/-- **Bridge B Complete End-to-End (`d₀ = 3`, `mass ≤ 6` → `PhysicalQuarticPacketSolve`)**:
On a reached physical site with global material phases `(phase, wave)`:
from the 6 base-pair normal-mean packets `(UU, UB, UC, BB, BC, CC)` (supplied ONCE,
independent of the three polarization wings!) and a wing-uniform degree-6 `MaterialWordPatch.Measured`
supplier (obtained e.g. from `materialGridCarrier_measured_at_mass` at `massCap = 6`),
automatically constructs all three displaced quadratic stages via `displacedModes_meanPacket`
and `exists_carrier_materialGrid_unitBlanks`, and concludes canonical `PhysicalQuarticPacketSolve`! -/
theorem physical_packet_of_displaced_material_grid_and_base_means
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    {ag : BufferedScalarAtlas idx n M}
    {c : idx → CriticalEmbedding.E n} {s : {x : ℝ // 0 < x}} {hs : (s : ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
    {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
    (blocks : PhysicalTransferBlocks ag)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (phase : κ → M → ℝ) (wave : κ → ℝ)
    (book : 4 * (16 : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * 16 ^ 2) ≤
        (blocks.block r).comparisonPrice)
    (R : MixedInverseRates) (base : MixedStageRates) (depth : ℕ)
    (origin : Cut → idx) (palette : Cut → Finset κ) (window : Cut → Set X)
    («π» : SmoothPartitionOfUnity Cut IM M univ)
    (cut r₀ r₁ r₂ : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    {M_UU E_UU M_UB E_UB M_UC E_UC M_BB E_BB M_BC E_BC M_CC E_CC : ℝ}
    (hM_UB : 0 ≤ M_UB) (hE_UB : 0 ≤ E_UB) (hM_UC : 0 ≤ M_UC) (hE_UC : 0 ≤ E_UC)
    (hM_BB : 0 ≤ M_BB) (hE_BB : 0 ≤ E_BB) (hM_BC : 0 ≤ M_BC) (hE_BC : 0 ≤ E_BC)
    (hM_CC : 0 ≤ M_CC) (hE_CC : 0 ≤ E_CC)
    (hM_fit : M_UU + 2 * M_UB + 2 * M_UC + 4 * M_BB + 4 * M_BC + 4 * M_CC ≤ (base.meanMovement : ℝ))
    (hE_fit : E_UU + 2 * E_UB + 2 * E_UC + 4 * E_BB + 4 * E_BC + 4 * E_CC ≤ (base.meanError : ℝ)) :
    let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r sampling p windows
    let L := site.withMaterialPhases phase wave
    let m := (blocks.block (r + 1)).grade
    let h := L.amplitude
    let order := m + 3 + depth
    let primary := displacedSeedRate r₀ r₁ r₂
    let rate := foldedPhysicalSeedRate j order 1 cut primary primary primary 0
    let st := rate.stageRates base τ
    let fees := highMassUnitFees (κ := κ) («ι» := idx) (q := q) (M := M)
      j β basis R.buffered ((2 * 3 : ℕ) : ℝ) (Nat.cast_nonneg _) m depth
    let solve := fun (i : Fin 4) (H : TensorSection (I := IM) (M := M)) (K : ℝ)
        (out : Set (QuarticWeight n M)) ↦
      QuarticComponentSolve L.chart L.obs i H L.reference m (Real.sqrt h) L.σ h L.δ K K out
    ∀ (U B C : Weight) (cover : MixedPrimaryCover L U),
      L.uses B (L.forcing U U U 0) →
      L.uses C (L.forcing U B U 1) →
      solve 0 0 1 {U.weight} →
      solve 1 (quarticSecondForcing L.demand U.weight) 5 {B.weight} →
      solve 2 (quarticThirdForcing U.weight B.weight) 5 {C.weight} →
      BaseMeanPacket L m (fun b u v z ↦ (mixedChartLift L U U U 0).formalMean b (L.chart b) u v z)
        M_UU E_UU →
      BaseMeanPacket L m (fun b u v z ↦ (mixedChartLift L U B U 1).formalMean b (L.chart b) u v z)
        (M_UB * L.δ ^ (-3 / 2 : ℝ)) (E_UB * L.δ ^ (-3 / 2 : ℝ)) →
      BaseMeanPacket L m (fun b u v z ↦ -(pairGramMean L U C b u v z + pairGramMean L C U b u v z))
        (M_UC * L.δ ^ (-3 : ℝ)) (E_UC * L.δ ^ (-3 : ℝ)) →
      BaseMeanPacket L m (fun b u v z ↦ -pairGramMean L B B b u v z)
        (M_BB * L.δ ^ (-3 : ℝ)) (E_BB * L.δ ^ (-3 : ℝ)) →
      BaseMeanPacket L m (fun b u v z ↦ -(pairGramMean L B C b u v z + pairGramMean L C B b u v z))
        (M_BC * L.δ ^ (-9 / 2 : ℝ)) (E_BC * L.δ ^ (-9 / 2 : ℝ)) →
      BaseMeanPacket L m (fun b u v z ↦ -pairGramMean L C C b u v z)
        (M_CC * L.δ ^ (-6 : ℝ)) (E_CC * L.δ ^ (-6 : ℝ)) →
      (∀ c₀, CarrierAncestryAt L U 1 (origin c₀) (window c₀) (palette c₀)) →
      (∀ c₀, IsOpen (window c₀)) →
      (∀ c₀, window c₀ ⊆ (L.chart (origin c₀)).target) →
      (∀ c₀ x, «π» c₀ x ≠ 0 → x ∈ (L.chart (origin c₀)).source ∧ L.chart (origin c₀) x ∈ window c₀) →
      3 ≤ base.gap * ((depth + 1 : ℕ) : ℝ) →
      fees.1 * ((base.determinant : ℝ) * h ^ base.gap) ≤ 1 →
      ∀ {loss₀ disc : ℝ}, 0 ≤ disc →
      st.cutLoss + (6 : ℝ) * cover.loss + st.seedLoss ≤ loss₀ →
      loss₀ + disc ≤ 1 / 40 →
      (let bill := carrierChainPrices (q := q) j β basis L R.buffered st m depth 3 cover.countRate;
        bill.1 * h ^ disc ≤ 1 ∧ bill.2 * h ^ disc ≤ 1) →
      (base.meanMovement : ℝ) ≤ 4 → (base.meanError : ℝ) ≤ 4 →
      (∀ (x y : ℝ), Wing (L.δ ^ 3) x y →
        let V := displacedModes U B C x y
        let selected := fun c₀ ↦ selectedReturnWordSet (palette c₀) 6 (window c₀) (L.forcing V V V 0 (origin c₀))
        ∃ patch : ∀ c₀ : Cut, Row → MaterialWordPatch L j (origin c₀) F q,
          (∀ c₀ l, l ∈ selected c₀ → (patch c₀ l).Measured β basis R order l) ∧
          (∀ c₀ l, l ∈ selected c₀ → window c₀ ⊆ (patch c₀ l).samples) ∧
          (∀ c₀ l, l ∈ selected c₀ → ∀ z ∈ (patch c₀ l).domain, z ∉ (patch c₀ l).body →
            «π» c₀ ((L.chart (origin c₀)).symm z) = 0) ∧
          (∀ c₀ l, l ∈ selected c₀ → ∀ z ∈ (patch c₀ l).samples ∩
              tsupport (fun z ↦ «π» c₀ ((L.chart (origin c₀)).symm z)),
            L.observedVelocityWindow U (origin c₀) order
              ⟨Real.sqrt (h ^ (patch c₀ l).exponent),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩ r₀ τ 0 z ∧
            L.observedVelocityWindow B (origin c₀) order
              ⟨Real.sqrt (h ^ (patch c₀ l).exponent),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩ r₁ τ 1 z ∧
            L.observedVelocityWindow C (origin c₀) order
              ⟨Real.sqrt (h ^ (patch c₀ l).exponent),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩ r₂ τ 2 z) ∧
          (∀ c₀ l, l ∈ selected c₀ → ∀ z ∈ (patch c₀ l).samples ∩
              tsupport (fun z ↦ «π» c₀ ((L.chart (origin c₀)).symm z)),
            ∃ (patchM : Set X) (cutoffFee : ℝ), IsOpen patchM ∧ z ∈ patchM ∧
              ForcingJet order
                ⟨Real.sqrt (h ^ (patch c₀ l).exponent),
                  Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
                patchM {z} (fun z ↦ «π» c₀ ((L.chart (origin c₀)).symm z)) cutoffFee ∧
              cut.Pays h L.δ τ 0 cutoffFee) ∧
          (∀ c₀ l, l ∈ selected c₀ → (L.chart (origin c₀)).symm '' (patch c₀ l).body ⊆ L.window (origin c₀)) ∧
          (∀ c₀ l, l ∈ selected c₀ → let w := h ^ (patch c₀ l).exponent
            L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (patch c₀ l).determinant / 2 ∧
            L.δ ^ (1 / 2 : ℝ) ≤ base.determinant * ((patch c₀ l).determinant / 2) ∧
            w / (Real.sqrt w * ((patch c₀ l).determinant / 2)) ≤
              base.determinant * h ^ base.gap) ∧
          (∀ b z, z ∈ L.obs b →
            (((activeIntegerPacketModes L.chart
                (fun a : Fin (Fintype.card (MixedGridEntries selected)) ↦ origin (mixedGridCell selected a))
                (fun a : Fin (Fintype.card (MixedGridEntries selected)) ↦
                  (patch (mixedGridCell selected a) (mixedGridLabel selected a)).body) b z).image
                (mixedGridCell selected)).card : ℝ) ≤ (base.cut : ℝ) * h ^ (-base.cutLoss))) →
      PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r
        (blockExponent r / 8192) p := by
  intro site L m h order primary rate st fees solve U B C cover priorB priorC first second third
    P_UU P_UB P_UC P_BB P_BC P_CC hancU hopenW hsubW hcov hdepth hsmall loss₀ disc hdisc_nn hres
    hsum hdisc hmM hmE wingPatches
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have ht : 0 < L.δ ^ 3 := pow_pos dp 3
  have wingSolve (x y : ℝ) (side : Wing (L.δ ^ 3) x y) :
      TightComponentSolve site.chart site.obs 1
        (quadSource site.demand (U.weight.field + x • C.weight.field + y • B.weight.field))
        site.reference m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ (1 / 40) 5 5 univ := by
    obtain ⟨patch, hmeas, hwinIn, hoff, hvelUBC, hmask, hinWin, hband, houter⟩ := wingPatches x y side
    have raw := quadratic_solve_of_displacedModes_material_grid j β basis site phase wave R base
      m depth U B C cover priorB priorC ht le_rfl side origin palette window «π» patch cut r₀ r₁ r₂
      τ hτ hM_UB hE_UB hM_UC hE_UC hM_BB hE_BB hM_BC hE_BC hM_CC hE_CC hM_fit hE_fit
      P_UU P_UB P_UC P_BB P_BC P_CC hancU hopenW hsubW hcov hmeas hwinIn hoff hvelUBC hmask hinWin
      hband hdepth hsmall houter hdisc_nn hres hsum hdisc hmM hmE
    exact TightComponentSolve.ofStandard raw
  have ht_eq : site.amplitude ^ (0 : ℝ) * site.δ ^ 3 = site.δ ^ 3 := by
    rw [Real.rpow_zero, one_mul]
  refine physical_packet_of_three_tight_quadratic_responses (c := c) (s := s) (hs := hs)
    (g := g) (p := p) blocks smooth μ hμ unit sampling windows book (γ := 0) (α_q := 1 / 40)
    (by norm_num) (by norm_num) U.weight B.weight C.weight first second third ?_ ?_ ?_
  · dsimp only [plus]; rw [ht_eq]; exact wingSolve _ _ .plus
  · dsimp only [reflected]; rw [ht_eq]; exact wingSolve _ _ .minus
  · dsimp only [axis]; rw [ht_eq]
    have last := wingSolve _ _ .axis
    rwa [zero_smul, add_zero] at last

end ReachedPacketClosure

end NeonDisplacedMeanGrid
end CriticalEmbedding.Convergence
end
