import CriticalEmbedding.Feedback.Neon2SplitFourthTensorBridge
import CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse
import CriticalEmbedding.Feedback.Neon2TwoScaleFourthAssembly

/-!
# Lightweight Left/Right Phase-Register & Box Helpers (`Neon2LeftRightPhases`)

Ultra-lightweight leaf module (ZERO `Coefficients/` imports, ZERO `MaterialHaarRoom`, ZERO
legacy `Neon2RoomToPrimaryLayerBridge`!) exporting the exact left/right register phase/wave merge
invariance lemmas and unconditional grid-box helper needed by `Neon2TwoBandDrivenClosure` and
`Neon2AttenuatedDrivenClosure`:

1. `mergeLeftRightPhases` & `mergeLeftRightWaves` (leaving `Sum.inl` untouched, moving `Sum.inr`
   to the right register),
2. `carrierTable_mergeLeftRight_left`, `observedVelocityWindow_mergeLeftRight_left`,
   `mixedFourthZeroForm_mergeLeftRight`, `mixedFourthZeroTensor_mergeLeftRight`,
3. `cover_withMaterialPhases_transport`,
4. `exists_physicalGrid_box` & `twoBandDrivenGrowth` (`= ⟨3, by norm_num⟩`, definitionally equal
   to `Neon2SingleLetterHarmonic.prestateDrivenGrowth`).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2LeftRightPhases

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.Neon2TwoScale

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- Concrete pre-state growth exponent `3` (definitionally equal to
`Neon2SingleLetterHarmonic.prestateDrivenGrowth`). -/
def twoBandDrivenGrowth : ℝ≥0 := ⟨3, by norm_num⟩

theorem twoBandDrivenGrowth_le_budget (n r : ℕ) :
    twoBandDrivenGrowth ≤ ((2 * nativeGridFeedbackDepth n r + 3 : ℕ) : ℝ≥0) := by
  change (3 : ℝ) ≤ ((2 * nativeGridFeedbackDepth n r + 3 : ℕ) : ℝ)
  have h : (3 : ℕ) ≤ 2 * nativeGridFeedbackDepth n r + 3 := by omega
  exact_mod_cast h

/-- Unconditional finite grid-stencil truncation box for any compact manifold, buffered atlas,
arbitrary chart origins, and positive mesh spacing. -/
theorem exists_physicalGrid_box {n : ℕ} {M «ι» : Type*}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype «ι»] [DecidableEq «ι»]
    (atlas : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (s : Pos)
    (origin : «ι» → E n) (mesh : Pos) :
    ∃ box : Finset (Fin n → ℤ),
      ∀ a x, x ∈ tsupport (atlas.part a) →
        gridCardinalStencil (nativeChart (atlas.nativeCharts c s a) (origin a) mesh x) ⊆ box :=
  exists_gridStencil_truncation atlas c s origin mesh

section LeftRightMerge

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Merge left-register phases (`Sum.inl`) and right-register phases (`Sum.inr`) into one
single phase table on `ℕ ⊕ ℕ`, leaving `Sum.inl` completely untouched. -/
def mergeLeftRightPhases (φ_L φ_R : Reg → M → ℝ) : Reg → M → ℝ
  | .inl k => φ_L (.inl k)
  | .inr k => φ_R (.inl k)

/-- Merge left-register wavelengths (`Sum.inl`) and right-register wavelengths (`Sum.inr`)
into one single wavelength table on `ℕ ⊕ ℕ`, leaving `Sum.inl` completely untouched. -/
def mergeLeftRightWaves (tune_L tune_R : Reg → ℝ) : Reg → ℝ
  | .inl k => tune_L (.inl k)
  | .inr k => tune_R (.inl k)

/-- Replacing the right-register phases/wavelengths (`Sum.inr`) leaves `WeightCarrierTable.integer`
unchanged for any weight `W` whose labels live strictly on `Sum.inl`. -/
theorem carrierTable_mergeLeftRight_left {W : Weight} (hleft : HasOnlyLeftLabels W)
    (φ_L φ_R : Reg → M → ℝ) (tune_L tune_R : Reg → ℝ) (e : OpenPartialHomeomorph M X) :
    WeightCarrierTable.integer W.weight W.label
        (fun k z ↦ mergeLeftRightPhases φ_L φ_R k (e.symm z)) (mergeLeftRightWaves tune_L tune_R) =
      WeightCarrierTable.integer W.weight W.label
        (fun k z ↦ φ_L k (e.symm z)) tune_L := by
  unfold WeightCarrierTable.integer
  congr 1
  funext j z
  unfold materialIntegerPhase
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  cases k with
  | inl m => rfl
  | inr m =>
    exfalso
    exact (Finsupp.mem_support_iff.mp hk) (hleft j m)

/-- Replacing the right-register phases/wavelengths leaves `observedVelocityWindow` unchanged
for any left-labelled weight `W`. -/
theorem observedVelocityWindow_mergeLeftRight_left {idx : Type*} [Fintype idx]
    (site : MixedPhysicalSite Reg idx n M)
    (φ_L φ_R : Reg → M → ℝ) (tune_L tune_R : Reg → ℝ)
    (W : Weight) (hleft : HasOnlyLeftLabels W)
    (i : idx) (N : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ) (z : X) :
    (site.withMaterialPhases (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)).observedVelocityWindow
      W i N ell rate τ prior z ↔
    (site.withMaterialPhases φ_L tune_L).observedVelocityWindow W i N ell rate τ prior z := by
  unfold MixedPhysicalSite.observedVelocityWindow
  have htab := carrierTable_mergeLeftRight_left hleft φ_L φ_R tune_L tune_R (site.chart i)
  change (∃ O fees, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart i).target ∧
      FullVelocityJetTable (WeightCarrierTable.integer W.weight W.label
        (fun k z ↦ mergeLeftRightPhases φ_L φ_R k ((site.chart i).symm z))
        (mergeLeftRightWaves tune_L tune_R)) (site.chart i) N ell O {z} fees ∧
      rate.Pays site.amplitude site.δ τ prior (∑ a, fees a)) ↔
    (∃ O fees, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart i).target ∧
      FullVelocityJetTable (WeightCarrierTable.integer W.weight W.label
        (fun k z ↦ φ_L k ((site.chart i).symm z)) tune_L) (site.chart i) N ell O {z} fees ∧
      rate.Pays site.amplitude site.δ τ prior (∑ a, fees a))
  rw [htab]

/-- Replacing the right-register phases/wavelengths leaves `mixedFourthZeroForm` unchanged
for any three left-labelled weights `A, B, C`. -/
theorem mixedFourthZeroForm_mergeLeftRight {idx : Type*} [Fintype idx]
    (site : MixedPhysicalSite Reg idx n M)
    (φ_L φ_R : Reg → M → ℝ) (tune_L tune_R : Reg → ℝ)
    (A B C : Weight) (hA : HasOnlyLeftLabels A) (hB : HasOnlyLeftLabels B) (hC : HasOnlyLeftLabels C)
    (o : idx) (z : X) :
    let L_both := site.withMaterialPhases (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)
    let L_left := site.withMaterialPhases φ_L tune_L
    mixedFourthZeroForm L_both A B C o z = mixedFourthZeroForm L_left A B C o z := by
  intro L_both L_left
  apply ContinuousLinearMap.ext; intro u
  apply ContinuousLinearMap.ext; intro v
  have hread (L : MixedPhysicalSite Reg idx n M) :
      mixedFourthZeroForm L A B C o z u v = (L.forcing A B C 2 o u v z).1 0 :=
    (quarticIntegerBinary_apply (A.carriers (L.phase o) (L.wavelength o))
      (B.carriers (L.phase o) (L.wavelength o)) (C.carriers (L.phase o) (L.wavelength o))
      (L.chart o) z u v 0 2).1
  rw [hread L_both, hread L_left]
  have hgram (P Q : Weight) (hP : HasOnlyLeftLabels P) (hQ : HasOnlyLeftLabels Q) :
      (physicalGramCoefficients (P.carriers (L_both.phase o) (L_both.wavelength o))
        (Q.carriers (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u v).1 0 =
      (physicalGramCoefficients (P.carriers (L_left.phase o) (L_left.wavelength o))
        (Q.carriers (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u v).1 0 := by
    have hPtab := carrierTable_mergeLeftRight_left hP φ_L φ_R tune_L tune_R (site.chart o)
    have hQtab := carrierTable_mergeLeftRight_left hQ φ_L φ_R tune_L tune_R (site.chart o)
    change formalTrigMean (physicalGramCoefficients (P.carriers (L_both.phase o) (L_both.wavelength o))
        (Q.carriers (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u v) =
      formalTrigMean (physicalGramCoefficients (P.carriers (L_left.phase o) (L_left.wavelength o))
        (Q.carriers (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u v)
    rw [physicalGramCoefficients_mean, physicalGramCoefficients_mean]
    have hPvel : ∀ j w, realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label
          (L_both.phase o) (L_both.wavelength o)) (site.chart o) z w j =
        realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label
          (L_left.phase o) (L_left.wavelength o)) (site.chart o) z w j := by
      intro j w
      change realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label
          (fun k z => mergeLeftRightPhases φ_L φ_R k ((site.chart o).symm z))
          (mergeLeftRightWaves tune_L tune_R)) (site.chart o) z w j =
        realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label
          (fun k z => φ_L k ((site.chart o).symm z)) tune_L) (site.chart o) z w j
      rw [hPtab]
    have hQvel : ∀ j w, realVelocityCoefficients (WeightCarrierTable.integer Q.weight Q.label
          (L_both.phase o) (L_both.wavelength o)) (site.chart o) z w j =
        realVelocityCoefficients (WeightCarrierTable.integer Q.weight Q.label
          (L_left.phase o) (L_left.wavelength o)) (site.chart o) z w j := by
      intro j w
      change realVelocityCoefficients (WeightCarrierTable.integer Q.weight Q.label
          (fun k z => mergeLeftRightPhases φ_L φ_R k ((site.chart o).symm z))
          (mergeLeftRightWaves tune_L tune_R)) (site.chart o) z w j =
        realVelocityCoefficients (WeightCarrierTable.integer Q.weight Q.label
          (fun k z => φ_L k ((site.chart o).symm z)) tune_L) (site.chart o) z w j
      rw [hQtab]
    have hL : jointLeftVelocity (B := Q.weight) (WeightCarrierTable.integer P.weight P.label
          (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u =
        jointLeftVelocity (B := Q.weight) (WeightCarrierTable.integer P.weight P.label
          (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u := by
      funext t; cases t with | inl s => exact hPvel s u | inr _ => rfl
    have hR : jointRightVelocity (A := P.weight) (WeightCarrierTable.integer Q.weight Q.label
          (L_both.phase o) (L_both.wavelength o)) (site.chart o) z v =
        jointRightVelocity (A := P.weight) (WeightCarrierTable.integer Q.weight Q.label
          (L_left.phase o) (L_left.wavelength o)) (site.chart o) z v := by
      funext t; cases t with | inl _ => rfl | inr s => exact hQvel s v
    have hlbl : jointVelocityLabels (P.carriers (L_both.phase o) (L_both.wavelength o))
          (Q.carriers (L_both.phase o) (L_both.wavelength o)) =
        jointVelocityLabels (P.carriers (L_left.phase o) (L_left.wavelength o))
          (Q.carriers (L_left.phase o) (L_left.wavelength o)) := by
      funext t; cases t with
      | inl s => cases s <;> rfl
      | inr s => cases s <;> rfl
    rw [hlbl, hL, hR]
  change (-(physicalGramCoefficients (A.carriers (L_both.phase o) (L_both.wavelength o))
        (C.carriers (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u v +
      physicalGramCoefficients (C.carriers (L_both.phase o) (L_both.wavelength o))
        (A.carriers (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u v +
      physicalGramCoefficients (B.carriers (L_both.phase o) (L_both.wavelength o))
        (B.carriers (L_both.phase o) (L_both.wavelength o)) (site.chart o) z u v)).1 0 =
    (-(physicalGramCoefficients (A.carriers (L_left.phase o) (L_left.wavelength o))
        (C.carriers (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u v +
      physicalGramCoefficients (C.carriers (L_left.phase o) (L_left.wavelength o))
        (A.carriers (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u v +
      physicalGramCoefficients (B.carriers (L_left.phase o) (L_left.wavelength o))
        (B.carriers (L_left.phase o) (L_left.wavelength o)) (site.chart o) z u v)).1 0
  simp only [Prod.fst_neg, Prod.fst_add, Finsupp.neg_apply, Finsupp.add_apply,
    hgram A C hA hC, hgram C A hC hA, hgram B B hB hB]

/-- Replacing right-register phases/wavelengths leaves `mixedFourthZeroTensor` identically unchanged
for any three left-labelled weights `A, B, C`. -/
theorem mixedFourthZeroTensor_mergeLeftRight {idx : Type*} [Fintype idx]
    (site : MixedPhysicalSite Reg idx n M) (φ_L φ_R : Reg → M → ℝ) (tune_L tune_R : Reg → ℝ)
    (A B C : Weight)
    (hA : HasOnlyLeftLabels A) (hB : HasOnlyLeftLabels B) (hC : HasOnlyLeftLabels C) :
    let L_both := site.withMaterialPhases (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)
    let L_left := site.withMaterialPhases φ_L tune_L
    mixedFourthZeroTensor L_both A B C = mixedFourthZeroTensor L_left A B C := by
  intro L_both L_left
  apply Subtype.ext
  funext x
  dsimp only [mixedFourthZeroTensor]
  have hform : ∀ o, mixedFourthZeroForm L_both A B C o = mixedFourthZeroForm L_left A B C o := fun o =>
    funext fun z => mixedFourthZeroForm_mergeLeftRight site φ_L φ_R tune_L tune_R A B C hA hB hC o z
  simp only [hform]
  rfl

/-- Transport a `MixedPrimaryCover` of `U` across `withMaterialPhases` without changing any field
(`source, body, primary, countRate, loss`, and `fourierCellPrimaryPalette` are all `rfl`). -/
def cover_withMaterialPhases_transport {idx : Type*} [Fintype idx]
    (site : MixedPhysicalSite Reg idx n M) (φ₁ φ₂ : Reg → M → ℝ) (tune₁ tune₂ : Reg → ℝ)
    {U : Weight} (cover : MixedPrimaryCover (site.withMaterialPhases φ₁ tune₁) U) :
    MixedPrimaryCover (site.withMaterialPhases φ₂ tune₂) U where
  source := cover.source
  body := cover.body
  primary := cover.primary
  closed := cover.closed
  realBody := cover.realBody
  imagBody := cover.imagBody
  label := cover.label
  countRate := cover.countRate
  loss := cover.loss
  count := cover.count

end LeftRightMerge

#print axioms twoBandDrivenGrowth_le_budget
#print axioms exists_physicalGrid_box
#print axioms carrierTable_mergeLeftRight_left
#print axioms observedVelocityWindow_mergeLeftRight_left
#print axioms mixedFourthZeroForm_mergeLeftRight
#print axioms mixedFourthZeroTensor_mergeLeftRight
#print axioms cover_withMaterialPhases_transport

end CriticalEmbedding.Feedback.Neon2LeftRightPhases
