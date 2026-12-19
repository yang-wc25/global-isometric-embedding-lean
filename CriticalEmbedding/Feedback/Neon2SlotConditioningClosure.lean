import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection
import CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra

/-!
# Unconditional Pre-State `SlotInverseConditioning` Closure from `OriginalRadialRoomTrace`

Closes the final conditioning seam between `Neon2TwoBandRootEntrance` (`cbk` at radius `r`,
`book := halfRadiusTemplates cbk hr` at radius `r / 2`, `bank : book.Anchors`,
`OriginalRadialRoomTrace bank R true`, `PurchasedNormalRowBounds ... I_row`) and
`Neon2HermiteStepSolver.SlotInverseConditioning` / `Neon2WeightedHermiteClosure` (importing ONLY
`NativeSmoothedShapeElection` and `Neon2SlotConditioningAlgebra` so it leaves
`CriticalEmbedding/Coefficients/` 100% untouched and avoids any `MaterialHaarRoom` name collision!).

Exposes the exact **Stage-A / Stage-B quantifier split** required by `Neon2TwoBandRootEntrance`:
- **Stage A (`I_row`-independent!)**: produces positive `(floor, cap_ang, freq, Bβ, B_left)`
  uniformly across every chart `i`, sign `side`, room, template center `k`, and full half-radius
  tube (`dist w nominal ≤ r / 2`, ZERO right-inverse assumption), so `dbl`, `hgrade`, `P_req`,
  `L₂`, and `J₂` are 100% Stage-A with zero circularity!
- **Stage B/C (`∀ I_row ≥ 0`)**: produces positive `(B_gram, B_comp)` and unconditionally
  constructs an explicit 1-slot `MaterialHaarRoom` `P_slot` on `R.normal` (`window = R.packet.window`,
  `basis = eb`, `samplingRadius = R.packet.samplingRadius`) whose frequency and `fieldRatio` match
  `R.packet.original j_R` and `R.packet.fieldRatio j_R c θ` **verbatim**, discharging all 9 fields of
  `RadialSlotConditioningData` (matching `SlotInverseConditioning` verbatim!) together with
  `‖ξ‖ ≤ freq` and `‖β‖ ≤ Bβ` from `OriginalRadialRoomTrace bank R true` +
  `PurchasedNormalRowBounds ... I_row` + Joint-LLL `SpectralSeparated`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2SlotConditioningClosure

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Endpoint
open CriticalEmbedding.SignedPencils.P03
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-! ## Section 1: Half-Radius Template Book & Stage-A/B Pre-State Conditioning Bounds -/

section PreStateBookConditioning

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

private theorem positive_floor_on_finset {α : Type*} [DecidableEq α]
    (f : α → ℝ) (hf : ∀ a, 0 < f a) (s : Finset α) :
    ∃ c : ℝ, 0 < c ∧ ∀ a ∈ s, c ≤ f a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc_pos, hc_le⟩ := ih
    refine ⟨min c (f a), lt_min hc_pos (hf a), fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hc_le b hb')

/-- The exact half-radius `OriginalTerminalTemplates` book exposed in `Neon2TwoBandRootEntrance`. -/
def halfRadiusTemplates {n : ℕ} {M «ι» : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M] [Fintype «ι»]
    {atlas : BufferedScalarAtlas «ι» n M} {g : Reference.Draft.Metric n M}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ ↦ 0)}
    {m : Incidence.MasterGroup.MasterChoices n} {ρ sf : Incidence.OldRows.OldLine n → M → ℝ}
    {θ : Fin 2 → M → ℝ} {d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε δ : ℝ} {C : Matrix (Fin (Incidence.FundedInventory.count n)) (Fin (Incidence.FundedInventory.colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ}
    {f : M → ReferenceAmbient n} {orderₚ : ℕ} {radius₁ : ℝ}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)} {w_a : (Incidence.OldRows.OldLine n) → M × ℝ → ℝ}
    {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (orderₚ := orderₚ)
      radius₁ w_a B}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := f) weight weak}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin («D».beforePulse + 1) ⊕ (Unit ⊕ Fin (criticalDim n - n))}
    {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι» → M}
    {met : Vg ≃L[ℝ] StrongDual ℝ Vg} {eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {laws : (i : «ι») → (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)) → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : (i : «ι») → (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)) → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies r)
    (hr : 0 < r) :
    OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies (r / 2) where
  rooms := cbk.rooms
  cover := cbk.cover
  margin := fun i side room ↦ (half_le_self hr.le).trans (cbk.margin i side room)
  template := fun i side room ↦ (cbk.template i side room).smaller (r / 2) (half_pos hr) (half_le_self hr.le)

/-- **Strictly Pre-State Book Conditioning Bounds with Stage-A/B Split
(`exists_prestate_book_slot_conditioning_bounds`)**:
From `cbk : OriginalTerminalTemplates ... r` (`0 < r`), produces:
- **Stage-A (`I_row`-independent)** positive `(floor, cap_ang, freq, Bβ, B_left)` holding uniformly
  across every chart `i`, sign `side`, room, template center `k`, half-radius perturbed raw jet `w`,
  shift `scale ∈ [0, r/2]`, `t ∈ L_a`, and radial dilation `α ∈ [1, 1 + r/2]`;
- **Stage-B/C (`∀ I_row ≥ 0`)** positive `(B_gram, B_comp)` holding whenever `w.2.1` admits a right
  inverse of operator norm `≤ I_row`. -/
theorem exists_prestate_book_slot_conditioning_bounds
    {n : ℕ} {M «ι» : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M] [Fintype «ι»]
    {atlas : BufferedScalarAtlas «ι» n M} {g : Reference.Draft.Metric n M}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ ↦ 0)}
    {m : Incidence.MasterGroup.MasterChoices n} {ρ sf : Incidence.OldRows.OldLine n → M → ℝ}
    {θ : Fin 2 → M → ℝ} {d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε δ : ℝ} {C : Matrix (Fin (Incidence.FundedInventory.count n)) (Fin (Incidence.FundedInventory.colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ}
    {f : M → ReferenceAmbient n} {orderₚ : ℕ} {radius₁ : ℝ}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)} {w_a : (Incidence.OldRows.OldLine n) → M × ℝ → ℝ}
    {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (orderₚ := orderₚ)
      radius₁ w_a B}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := f) weight weak}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin («D».beforePulse + 1) ⊕ (Unit ⊕ Fin (criticalDim n - n))}
    {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι» → M}
    {met : Vg ≃L[ℝ] StrongDual ℝ Vg} {eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {laws : (i : «ι») → (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)) → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : (i : «ι») → (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)) → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (q := q) (fields := fields) j₀ basis₀ chart met eb laws bodies r)
    (hr : 0 < r)
    (hmet_pos : ∀ w : Vg, w ≠ 0 → 0 < met w w)
    (cp : ∀ i : «ι», ContinuousOn
      (fun p : HeldChartMark (CriticalEmbedding.E n) (n / 20) × Vg ↦
        nominalShape (spray := spray) (q := q) (fields := fields) (g := g) j₀ basis₀ (chart i) p.1)
      (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)))
    (ca : ∀ i : «ι», ContinuousOn
      (fun p : HeldChartMark (CriticalEmbedding.E n) (n / 20) × Vg ↦
        nominalJet (spray := spray) (q := q) (fields := fields) (g := g) j₀ basis₀ (chart i) p.1)
      (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)))
    (compact : ∀ i l k, IsCompact (bodies i l k)) :
    let book := halfRadiusTemplates cbk hr
    ∃ floor cap_ang freq Bβ B_left : ℝ,
      0 < floor ∧ 0 < cap_ang ∧ 0 < freq ∧ 0 < Bβ ∧ 0 < B_left ∧
      (∀ (i : «ι») (side : Bool) (a : book.Address i side)
        (w : ((HeldChartMark (CriticalEmbedding.E n) (n / 20) × Vg) × (CriticalEmbedding.E qFrame →L[ℝ] CriticalEmbedding.E qFrame)) ×
          ((Vg →L[ℝ] CriticalEmbedding.E qFrame) × (CriticalEmbedding.E n →L[ℝ] Vg →L[ℝ] CriticalEmbedding.E qFrame))),
        _root_.dist w ((a.mark, a.action), a.nominalJetPair book) ≤ r / 2 →
        let T := book.template i side a.room
        let cell := T.cell a.center
        let src := T.source a.center.val
        let L_a := bodies i (a.haarSheet (registry := book)) (a.haarArity (registry := book))
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_a, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          let pt := (w, cell.sectionPoint w + scale • t)
          let ξ := src.chart (1, cell.angle pt)
          let gain := radialGroundGain n α / α
          (∀ u : CriticalEmbedding.E n,
            floor * ‖u‖ ^ 2 ≤ markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
          ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
          ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
          ‖α • ξ‖ ≤ freq ∧
          ‖(fun l : Fin 2 ↦ gain • cell.right pt l)‖ ≤ Bβ ∧
          (∀ l : Fin 2, ‖gain⁻¹ • cell.left pt l‖ ≤ B_left)) ∧
      ∀ (I_row : ℝ), 0 ≤ I_row →
        ∃ B_gram B_comp : ℝ, 0 < B_gram ∧ 0 < B_comp ∧
          ∀ (i : «ι») (side : Bool) (a : book.Address i side)
            (w : ((HeldChartMark (CriticalEmbedding.E n) (n / 20) × Vg) × (CriticalEmbedding.E qFrame →L[ℝ] CriticalEmbedding.E qFrame)) ×
              ((Vg →L[ℝ] CriticalEmbedding.E qFrame) × (CriticalEmbedding.E n →L[ℝ] Vg →L[ℝ] CriticalEmbedding.E qFrame))),
            _root_.dist w ((a.mark, a.action), a.nominalJetPair book) ≤ r / 2 →
            (∃ R_inv : CriticalEmbedding.E qFrame →L[ℝ] Vg,
              w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame) ∧ ‖R_inv‖ ≤ I_row) →
            let T := book.template i side a.room
            let cell := T.cell a.center
            let src := T.source a.center.val
            let L_a := bodies i (a.haarSheet (registry := book)) (a.haarArity (registry := book))
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_a, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, cell.sectionPoint w + scale • t)
              let ξ := src.chart (1, cell.angle pt)
              let pair := nativePhysicalPair j₀ met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
              gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
              ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ (CriticalEmbedding.E n))
                (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w.2.1 (α • ξ)) ≤ B_comp := by
  classical
  intro book
  let Idx := Σ i : «ι», Σ side : Bool, Σ room : cbk.rooms i side, (cbk.template i side room).centers
  have each (idx : Idx) :=
    cell_halfRadius_conditioning_bounds (cbk.template idx.1 idx.2.1 idx.2.2.1)
      hmet_pos (cp idx.1) (ca idx.1) (compact idx.1) idx.2.2.2
  choose fl cap_a fr bb bl hfl hcap hfr hbb hbl hbdA hbdB using each
  obtain ⟨floor, hfloor_pos, hfloor_le⟩ := positive_floor_on_finset fl hfl Finset.univ
  let sumMax (p : Idx → ℝ) : ℝ := 1 + ∑ idx : Idx, p idx
  have hsum_pos (p : Idx → ℝ) (hp : ∀ idx, 0 < p idx) : 0 < sumMax p := by
    have hnn : 0 ≤ ∑ idx : Idx, p idx := Finset.sum_nonneg fun idx _ ↦ (hp idx).le
    dsimp only [sumMax]; linarith
  have hsum_le (p : Idx → ℝ) (hp : ∀ idx, 0 < p idx) (idx : Idx) : p idx ≤ sumMax p := by
    have h1 := Finset.single_le_sum (fun j _ ↦ (hp j).le) (Finset.mem_univ idx)
    dsimp only [sumMax]; linarith
  refine ⟨floor, sumMax cap_a, sumMax fr, sumMax bb, sumMax bl,
    hfloor_pos, hsum_pos cap_a hcap, hsum_pos fr hfr, hsum_pos bb hbb, hsum_pos bl hbl, ?_, ?_⟩
  · intro i side a w hw T cell src L_a scale hscale t ht α hα
    let idx : Idx := ⟨i, side, a.room, a.center⟩
    let z_a : a.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
      ⟨(a.mark, a.action), a.inCore, a.orthogonal⟩
    have h_one := hbdA idx z_a a.selected w hw scale hscale t ht α hα
    exact ⟨fun u ↦ (mul_le_mul_of_nonneg_right (hfloor_le idx (Finset.mem_univ idx)) (sq_nonneg ‖u‖)).trans (h_one.1 u),
      h_one.2.1.trans (hsum_le cap_a hcap idx),
      h_one.2.2.1.trans (hsum_le cap_a hcap idx),
      h_one.2.2.2.1.trans (hsum_le fr hfr idx),
      h_one.2.2.2.2.1.trans (hsum_le bb hbb idx),
      fun l ↦ (h_one.2.2.2.2.2 l).trans (hsum_le bl hbl idx)⟩
  · intro I_row hI0
    choose bg bc hbg hbc hbd_I using fun idx : Idx ↦ hbdB idx I_row hI0
    refine ⟨sumMax bg, sumMax bc, hsum_pos bg hbg, hsum_pos bc hbc, ?_⟩
    intro i side a w hw hinv T cell src L_a scale hscale t ht α hα
    let idx : Idx := ⟨i, side, a.room, a.center⟩
    let z_a : a.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
      ⟨(a.mark, a.action), a.inCore, a.orthogonal⟩
    have h_two := hbd_I idx z_a a.selected w hw hinv scale hscale t ht α hα
    exact ⟨h_two.1.trans (hsum_le bg hbg idx), h_two.2.trans (hsum_le bc hbc idx)⟩

end PreStateBookConditioning

/-! ## Section 2: Unconditional `RadialSlotConditioningData` Discharge from `OriginalRadialRoomTrace` -/

section RadialRoomTraceConditioning

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

/-- Exact 9-field linear-algebraic slot conditioning package on `MaterialHaarRoom`, matching
`Neon2HermiteStepSolver.SlotInverseConditioning` verbatim (using `P.fieldRatio` and
`Neon2SlotConditioningAlgebra.ordinaryPhysicalRowPrice`, which is definitionally identical to
`Neon2OrdinaryHermiteRows.ordinaryPhysicalRowPrice`). -/
structure RadialSlotConditioningData
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M]
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)}
    {F₁ : M → CriticalEmbedding.E (criticalDim n)}
    {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ₁ : ℝ}
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) F₁ chart σ₁}
    {yc : CriticalEmbedding.E n}
    (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (c : CriticalEmbedding.E n) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (ε floor cap B_gram B_comp B_left : ℝ) where
  std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  hsep : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε
  hgauss :
    let field := P.original j
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let H := field.angular.hessian pt
    let imagH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    let realH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    (∀ u : CriticalEmbedding.E n, floor * ‖u‖ ^ 2 ≤ imagH u u) ∧ ‖imagH‖ ≤ cap ∧ ‖realH‖ ≤ cap
  hcorank :
    let field := P.original j
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    Module.finrank ℝ (mixedStressPencil N₁.stress (N₁.row c) (field.frequency pt)).ker = 2
  hgram :
    let field := P.original j
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
    let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian pt)) pair.1
    (1 + ordinaryPrimitiveGramPrice 2 U) * (1 + Neon2SlotConditioningAlgebra.ordinaryPhysicalRowPrice 2 U) ^ 2 *
      (1 + (2 * |spectralMinus (gramCross U) (gramDet U)|)⁻¹) ≤ B_gram
  T_comp : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)
  hT_spec :
    let field := P.original j
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let phys := field.angular.physical pt (field.inside c hc t)
    let q_left : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
    ∀ r : StrongDual ℝ (N₁.row c).ker,
      (∀ i : Fin 2, r (q_left i) = 0) ↔ mixedStressPencil N₁.stress (N₁.row c) (field.frequency pt) (T_comp r) = r
  hT_norm : ∀ r : StrongDual ℝ (N₁.row c).ker, ‖T_comp r‖ ≤ B_comp * ‖r‖
  hleft :
    let field := P.original j
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    ∀ i : Fin 2, ‖field.angular.left pt i‖ ≤ B_left

/-- Internal stress-aligned builder: eliminating `N.stress = j₀` by `subst` so
`frozen_purchased_angular_field` constructs the 1-slot radial `MaterialHaarRoom` with zero casts. -/
private theorem radialSlotRoom_of_address_box
    {n : ℕ} {M A_stem Hh : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [T2Space M]
    {P_cub K_cub : Type*} {κ_cub : Type*}
    [NormedAddCommGroup P_cub] [NormedSpace ℝ P_cub]
    [NormedAddCommGroup K_cub] [NormedSpace ℝ K_cub]
    [Fintype κ_cub]
    {F_ref : M → CriticalEmbedding.E (criticalDim n)}
    {e_ref : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ_ref : ℝ}
    (N : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) F_ref e_ref σ_ref)
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    (stressEq : N.stress = j₀)
    {C₀ : StressCoordinateModel n →L[ℝ] CriticalEmbedding.E (criticalDim n - n)}
    {D₀ : CriticalEmbedding.E n →L[ℝ] StressCoordinateModel n →L[ℝ] CriticalEmbedding.E (criticalDim n - n)}
    (cell : NativeMarkedCell 96 A_stem P_cub (CriticalEmbedding.E n) (StressCoordinateModel n)
      (CriticalEmbedding.E (criticalDim n - n)) (Fin n))
    (src : NativeCubicCenter 96 j₀ (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis C₀ D₀ P_cub K_cub κ_cub)
    (stem : A_stem)
    (laws : Hh → ∀ k, Measure (NativeMarkSource 96 k))
    (bodies : Hh → ∀ k, Set (NativeMarkSource 96 k))
    (baseₗ : Hh) (hHaar : (laws baseₗ cell.d).IsAddHaarMeasure)
    (hComp : IsCompact (bodies baseₗ cell.d))
    (y : CriticalEmbedding.E n) (rad_box : ℝ) (hrad_pos : 0 < rad_box)
    (hdom_ball : Metric.ball y rad_box ⊆ N.domain)
    (hop_guard : IsOpen cell.guard) (hsm_guard : cell.smoothOnGuard)
    (hworks_ball : ∀ z ∈ Metric.ball y rad_box,
      cell.works j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        src (laws baseₗ cell.d) (bodies baseₗ cell.d) (frozen_mean_jet N stem z))
    (P_window : Set (CriticalEmbedding.E n)) (P_open : IsOpen P_window) (P_atCenter : y ∈ P_window)
    (P_graph : KernelAtlasChart N.row (N.row y).ker y)
    (P_coords : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E n)
    (P_inGraph : P_window ⊆ P_graph.domain) (P_inDomain : P_window ⊆ N.domain)
    (hP_sub_ball : P_window ⊆ Metric.ball y rad_box)
    (a : ℝ) (ha_pos : 0 < a) (ha_scale : a ≤ cell.scale)
    (mark_ang : CriticalEmbedding.E n → bodies baseₗ cell.d → MeanAngularMark n)
    (hmark_ang : ∀ z t,
      let jet := frozen_mean_jet N stem z
      let node := (jet, cell.sectionPoint jet + a • t.val)
      let damp := markHessianForm (cell.hessian node) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      mark_ang z t = N.complexColumnMark z (src.chart (1, cell.angle node))
        (cell.right node 0) (cell.right node 1) (nativeGaussianMass damp))
    (hmass_ang : 0 < compactMaterialHaar (bodies baseₗ cell.d) (laws baseₗ cell.d) univ)
    (hreg_ang_ball : ContDiffOn ℝ ∞
      (fun z ↦ N.primaryColumn z (compactMaterialHaar (bodies baseₗ cell.d) (laws baseₗ cell.d)) (mark_ang z))
      (Metric.ball y rad_box))
    (hint_ang_ball : ∀ z ∈ Metric.ball y rad_box,
      Integrable (fun t ↦ N.primaryIntegrand z (mark_ang z t))
        (compactMaterialHaar (bodies baseₗ cell.d) (laws baseₗ cell.d)))
    (c : CriticalEmbedding.E n) (hc : c ∈ P_window)
    (hmet_c : N.metric c = registeredStressCoordinateMetric n)
    (u_ang : NativeMarkSource 96 cell.d) (hu_mem : u_ang ∈ bodies baseₗ cell.d)
    (s_rad : ℝ) (hs_mem : s_rad ∈ nativeRadialInterval)
    {ε floor cap_ang freq Bβ B_left B_gram B_comp : ℝ}
    (hsep : Endpoint.SpectralSeparated
      (nativePhysicalRatio j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (N.row c) (fderiv ℝ N.row c)
        (src.chart (1, cell.angle (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + a • u_ang)))
        (cell.right (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + a • u_ang))
        (cell.left (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + a • u_ang))
        (cell.hessian (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + a • u_ang))) ε)
    (hbd_slot :
      let pt_cell := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + a • u_ang)
      let α := 1 + a * (s_rad + 1 / 2)
      let ξ := src.chart (1, cell.angle pt_cell)
      let gain := radialGroundGain n α / α
      let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n)
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (N.row c) (fderiv ℝ N.row c) ξ
        (cell.right pt_cell) (cell.left pt_cell)
      (∀ u : CriticalEmbedding.E n,
        floor * ‖u‖ ^ 2 ≤ markHessianForm (α • cell.hessian pt_cell) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
      ‖markHessianForm (α • cell.hessian pt_cell) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
      ‖markHessianForm (α • cell.hessian pt_cell) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
      ‖α • ξ‖ ≤ freq ∧
      ‖(fun l : Fin 2 ↦ gain • cell.right pt_cell l)‖ ≤ Bβ ∧
      (∀ l : Fin 2, ‖gain⁻¹ • cell.left pt_cell l‖ ≤ B_left) ∧
      gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
      ContinuousLinearMap.opNorm (E := StrongDual ℝ (N.row c).ker) (F := StrongDual ℝ (CriticalEmbedding.E n))
        (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ (N.row c) (α • ξ)) ≤ B_comp) :
    let met := registeredStressCoordinateMetric n
    let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let pt_cell := (frozen_mean_jet N stem c, cell.sectionPoint (frozen_mean_jet N stem c) + a • u_ang)
    let α := 1 + a * (s_rad + 1 / 2)
    ∃ (P_slot : MaterialHaarRoom (nativeRadialLaws laws) (nativeRadialBodies bodies) N y)
      (t_0 : nativeRadialBodies bodies (P_slot.sheet 0) (P_slot.arity 0))
      (hwin : P_slot.window = P_window),
      P_slot.basis = eb ∧
      P_slot.samplingRadius = a ∧
      (P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
        α • src.chart (1, cell.angle pt_cell) ∧
      P_slot.fieldRatio 0 c t_0 =
        nativePhysicalRatio j₀ met eb (N.row c) (fderiv ℝ N.row c)
          (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell) (cell.hessian pt_cell) ∧
      Nonempty (RadialSlotConditioningData P_slot 0 c (hwin.symm ▸ hc) t_0 ε
        floor cap_ang B_gram B_comp B_left) ∧
      ‖(P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)‖ ≤ freq ∧
      ‖(P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)‖ ≤ Bβ := by
  classical
  subst stressEq
  intro met eb pt_cell α
  let Bdy := bodies baseₗ cell.d
  let rawJet := frozen_mean_jet N stem
  let offset := fun z ↦ cell.sectionPoint (rawJet z)
  have hmet_pos : ∀ w : StressCoordinateModel n, w ≠ 0 → 0 < met w w :=
    registeredStressCoordinateMetric_positive n
  have hy_ball : y ∈ Metric.ball y rad_box := Metric.mem_ball_self hrad_pos
  let G_ang := frozen_purchased_angular_field (N := N) (hy := hdom_ball hy_ball)
    (metric := met) (basis := eb) (source := src) (cell := cell) (stem := stem)
    (opened := hop_guard) (smooth := hsm_guard) (works := hworks_ball y hy_ball) hmet_pos
  have hoff_sm : ContDiffOn ℝ ∞ offset P_window := fun z hz ↦
    ((hworks_ball z (hP_sub_ball hz)).2.1.comp z
      ((frozen_mean_jet_smooth N stem).contDiffAt
        (N.openDomain.mem_nhds (P_inDomain hz)))).contDiffWithinAt
  have hinside_ang (z : CriticalEmbedding.E n) (hz : z ∈ P_window) (t : Bdy) :
      (z, offset z + a • t.val) ∈ G_ang.guard := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfiber⟩ := hworks_ball z (hP_sub_ball hz)
    exact ⟨P_inDomain hz, (hfiber a ha_pos ha_scale).1 t.property⟩
  let field_ang : MaterialHaarField N eb cell.d Bdy P_window a mark_ang :=
    { anchor := (y, offset y)
      frequency := fun p ↦ src.chart (1, cell.angle (frozen_mean_point (N := N) cell stem p))
      angular := G_ang
      offset := offset
      offsetSmooth := hoff_sm
      inside := hinside_ang
      realizes := fun z _ t ↦ hmark_ang z t }
  -- Balanced radial field on `N`
  let L_sp := nativeRadialSourceSplit cell.d
  let ptMap := fun p : CriticalEmbedding.E n × NativeMarkSource 96 (cell.d + 1) ↦ (p.1, L_sp p.2)
  have hptMap_sm : ContDiff ℝ ∞ ptMap := contDiff_fst.prodMk (L_sp.contDiff.comp contDiff_snd)
  obtain ⟨R_ang, hframes_rad, hguard_rad, hhess_rad, _, hcol_rad⟩ :=
    exists_balanced_radial_field_with_frames N field_ang.angular
  let anchor_rad := (field_ang.anchor.1, L_sp.symm (field_ang.anchor.2, 0))
  let freq_rad := fun p ↦ radialFactor (ptMap p) • field_ang.frequency (radialBasePoint (ptMap p))
  have hatAnchor : ptMap anchor_rad = (field_ang.anchor.1, (field_ang.anchor.2, 0)) := by
    simp [ptMap, anchor_rad]
  let ang_rad : NativeAngularField N eb (fderiv ℝ N.row) freq_rad anchor_rad :=
    { guard := ptMap ⁻¹' R_ang.guard
      isOpen_guard := R_ang.isOpen_guard.preimage hptMap_sm.continuous
      anchor := hatAnchor.symm ▸ R_ang.anchor
      inDomain := fun _ hp ↦ R_ang.inDomain _ hp
      right := fun p ↦ R_ang.right (ptMap p)
      left := fun p ↦ R_ang.left (ptMap p)
      hessian := fun p ↦ R_ang.hessian (ptMap p)
      face := R_ang.face.comp hptMap_sm.contDiffOn (fun _ hp ↦ hp)
      smoothRight := fun l ↦ (R_ang.smoothRight l).comp hptMap_sm.contDiffOn (fun _ hp ↦ hp)
      smoothLeft := fun l ↦ (R_ang.smoothLeft l).comp hptMap_sm.contDiffOn (fun _ hp ↦ hp)
      smoothHessian := R_ang.smoothHessian.comp hptMap_sm.contDiffOn (fun _ hp ↦ hp)
      physical := fun _ hp ↦ R_ang.physical _ hp }
  let off_rad := fun z ↦ L_sp.symm (field_ang.offset z, a / 2)
  let eval_rad := fun z (t : nativeRadialBody Bdy) ↦ (z, off_rad z + a • t.val)
  let val_ang := fun z (t : nativeRadialBody Bdy) ↦
    (z, field_ang.offset z + a • (nativeRadialAngularKey Bdy t).val)
  let α_of := fun (t : nativeRadialBody Bdy) ↦ 1 + a * ((L_sp t.val).2 + 1 / 2)
  have hbase_rad (z : CriticalEmbedding.E n) (t : nativeRadialBody Bdy) :
      radialBasePoint (ptMap (eval_rad z t)) = val_ang z t := by
    simp [radialBasePoint, ptMap, eval_rad, val_ang, off_rad, nativeRadialAngularKey, L_sp]
  have hfac_rad (z : CriticalEmbedding.E n) (t : nativeRadialBody Bdy) :
      radialFactor (ptMap (eval_rad z t)) = α_of t := by
    simp [radialFactor, ptMap, eval_rad, off_rad, α_of]; ring
  have hinside_rad (z : CriticalEmbedding.E n) (hz : z ∈ P_window) (t : nativeRadialBody Bdy) :
      ptMap (eval_rad z t) ∈ R_ang.guard := by
    rw [hguard_rad]
    refine ⟨hbase_rad z t ▸ field_ang.inside z hz _, ?_⟩
    change 0 < radialFactor (ptMap (eval_rad z t))
    rw [hfac_rad]
    have hlow : -(1 / 2 : ℝ) ≤ (L_sp t.val).2 := t.property.2.1
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha_pos.le (by linarith))
  let mark_rad : CriticalEmbedding.E n → nativeRadialBody Bdy → MeanAngularMark n :=
    fun z t ↦ N.complexColumnMark z (freq_rad (eval_rad z t))
      (ang_rad.right (eval_rad z t) 0) (ang_rad.right (eval_rad z t) 1)
      (ang_rad.gaussianMass (eval_rad z t))
  let field_rad : MaterialHaarField N eb (cell.d + 1) (nativeRadialBody Bdy) P_window a mark_rad :=
    { anchor := anchor_rad
      frequency := freq_rad
      angular := ang_rad
      offset := off_rad
      offsetSmooth := L_sp.symm.contDiff.comp_contDiffOn (field_ang.offsetSmooth.prodMk contDiffOn_const)
      inside := hinside_rad
      realizes := fun _ _ _ ↦ rfl }
  have hinteg_eq (z : CriticalEmbedding.E n) (hz : z ∈ P_window) (t : nativeRadialBody Bdy) :
      N.primaryIntegrand z (mark_rad z t) =
        N.primaryIntegrand z (mark_ang z (nativeRadialAngularKey Bdy t)) := by
    rw [field_ang.realizes z hz (nativeRadialAngularKey Bdy t)]
    change N.primaryIntegrand z (N.complexColumnMark _ _ _ _ _) =
      N.primaryIntegrand z (N.complexColumnMark _ _ _ _ _)
    rw [N.complexColumnMark_value, N.complexColumnMark_value]
    change R_ang.unitColumn (ptMap (eval_rad z t)) = field_ang.angular.unitColumn (val_ang z t)
    rw [(hcol_rad _ (hinside_rad z hz t)).1, hbase_rad]
  let _ : (laws baseₗ cell.d).IsAddHaarMeasure := hHaar
  let ν_ang := compactMaterialHaar Bdy (laws baseₗ cell.d)
  let ν_rad := compactMaterialHaar (nativeRadialBody Bdy) (nativeRadialLaw (laws baseₗ cell.d))
  have hproj_law : ν_rad.map (nativeRadialAngularKey Bdy) = ν_ang :=
    nativeRadialLaw_angular (laws baseₗ cell.d) Bdy hComp
  have hmass_rad : 0 < ν_rad univ := by
    have h1 := congrArg (fun ν : Measure Bdy ↦ ν univ) hproj_law
    rw [Measure.map_apply (nativeRadialAngularKey_continuous Bdy).measurable MeasurableSet.univ,
      preimage_univ] at h1
    exact h1.symm ▸ hmass_ang
  have hint_rad (z : CriticalEmbedding.E n) (hz : z ∈ P_window) :
      Integrable (fun t ↦ N.primaryIntegrand z (mark_rad z t)) ν_rad := by
    have h1 := hint_ang_ball z (hP_sub_ball hz)
    change Integrable (fun t ↦ N.primaryIntegrand z (mark_ang z t)) ν_ang at h1
    rw [← hproj_law] at h1
    exact (h1.comp_measurable (nativeRadialAngularKey_continuous Bdy).measurable).congr
      (ae_of_all _ fun t ↦ (hinteg_eq z hz t).symm)
  have hcol_eq (z : CriticalEmbedding.E n) (hz : z ∈ P_window) :
      N.primaryColumn z ν_rad (mark_rad z) = N.primaryColumn z ν_ang (mark_ang z) := by
    change (∫ t, N.primaryIntegrand z (mark_rad z t) ∂ν_rad) =
      ∫ t, N.primaryIntegrand z (mark_ang z t) ∂ν_ang
    have h1 := hint_ang_ball z (hP_sub_ball hz)
    change Integrable (fun t ↦ N.primaryIntegrand z (mark_ang z t)) ν_ang at h1
    rw [← hproj_law] at h1 ⊢
    rw [integral_map (nativeRadialAngularKey_continuous Bdy).measurable.aemeasurable h1.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun t ↦ hinteg_eq z hz t)
  let P_slot : MaterialHaarRoom (nativeRadialLaws laws) (nativeRadialBodies bodies) N y :=
    { count := 1
      positiveCount := Nat.one_pos
      sheet := fun _ ↦ baseₗ
      arity := fun _ ↦ cell.d + 1
      mark := fun _ ↦ mark_rad
      graph := P_graph
      coordinates := P_coords
      window := P_window
      openWindow := P_open
      atCenter := P_atCenter
      basis := eb
      samplingRadius := a
      radius_pos := ha_pos
      original := fun _ ↦ field_rad
      inGraph := P_inGraph
      inDomain := P_inDomain
      mass := fun _ ↦ hmass_rad
      integrable := fun z hz _ ↦ hint_rad z hz
      regular := fun _ ↦ (hreg_ang_ball.mono hP_sub_ball).congr hcol_eq }
  let t_0 : nativeRadialBody Bdy := ⟨L_sp.symm (u_ang, s_rad), by
    change L_sp (L_sp.symm (u_ang, s_rad)) ∈ Bdy ×ˢ nativeRadialInterval
    rw [L_sp.apply_symm_apply]
    exact ⟨hu_mem, hs_mem⟩⟩
  have ht0_ang : (nativeRadialAngularKey Bdy t_0).val = u_ang := by
    simp [nativeRadialAngularKey, t_0, L_sp]
  have ht0_rad : (L_sp t_0.val).2 = s_rad := by simp [t_0, L_sp]
  have hα_eq : α_of t_0 = α := by simp only [α_of, ht0_rad, α]
  have hα_pos : 0 < α := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha_pos.le (by linarith [hs_mem.1]))
  have hgain_ne : radialGroundGain n α / α ≠ 0 := (div_pos (radialGroundGain_pos n hα_pos) hα_pos).ne'
  have hpt_rad_base : frozen_mean_point (N := N) cell stem (val_ang c t_0) = pt_cell := by
    simp only [frozen_mean_point, val_ang, ht0_ang, pt_cell, rawJet, offset, field_ang]
  have hfreq_slot_eq :
      (P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
        α • src.chart (1, cell.angle pt_cell) := by
    change radialFactor (ptMap (eval_rad c t_0)) •
      src.chart (1, cell.angle (frozen_mean_point (N := N) cell stem (radialBasePoint (ptMap (eval_rad c t_0))))) = _
    rw [hfac_rad, hbase_rad, hpt_rad_base, hα_eq]
  have hratio_slot_eq : P_slot.fieldRatio 0 c t_0 =
      nativePhysicalRatio N.stress met eb (N.row c) (fderiv ℝ N.row c)
        (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell) (cell.hessian pt_cell) := by
    have hcol_at := (hcol_rad (ptMap (eval_rad c t_0)) (hinside_rad c hc t_0)).2
    have h1 : P_slot.fieldRatio 0 c t_0 =
        nativePhysicalRatio N.stress (N.metric c) eb (N.row c) (fderiv ℝ N.row c)
          (field_ang.frequency (val_ang c t_0)) (field_ang.angular.right (val_ang c t_0))
          (field_ang.angular.left (val_ang c t_0)) (field_ang.angular.hessian (val_ang c t_0)) := by
      simpa only [MaterialHaarRoom.fieldRatio, P_slot, field_rad, eval_rad, hbase_rad] using hcol_at
    rw [h1, hmet_c]
    simp only [field_ang, G_ang, frozen_purchased_angular_field, hpt_rad_base]
  have hright_eq :
      (P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
        fun l : Fin 2 ↦ (radialGroundGain n α / α) • cell.right pt_cell l := by
    change R_ang.right (ptMap (eval_rad c t_0)) = _
    rw [(hframes_rad (ptMap (eval_rad c t_0))).1, hfac_rad, hbase_rad, hα_eq]
    simp only [field_ang, G_ang, frozen_purchased_angular_field, hpt_rad_base]
  have hleft_eq :
      (P_slot.original 0).angular.left (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
        fun l : Fin 2 ↦ (radialGroundGain n α / α)⁻¹ • cell.left pt_cell l := by
    change R_ang.left (ptMap (eval_rad c t_0)) = _
    rw [(hframes_rad (ptMap (eval_rad c t_0))).2, hfac_rad, hbase_rad, hα_eq]
    simp only [field_ang, G_ang, frozen_purchased_angular_field, hpt_rad_base]
  have hhess_eq :
      (P_slot.original 0).angular.hessian (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
        α • cell.hessian pt_cell := by
    change R_ang.hessian (ptMap (eval_rad c t_0)) = _
    rw [hhess_rad, hfac_rad, hbase_rad, hα_eq]
    simp only [field_ang, G_ang, frozen_purchased_angular_field, hpt_rad_base]
  have hpair_eq :
      nativePhysicalPair N.stress (N.metric c) P_slot.basis (N.row c) (fderiv ℝ N.row c)
        ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
        ((P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
        ((P_slot.original 0).angular.left (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)) =
      ((nativePhysicalPair N.stress met eb (N.row c) (fderiv ℝ N.row c)
          (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)).1,
       α • (nativePhysicalPair N.stress met eb (N.row c) (fderiv ℝ N.row c)
          (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)).2) := by
    rw [hmet_c, hfreq_slot_eq, hright_eq, hleft_eq]
    exact native_pair_radial N.stress met eb (N.row c) (fderiv ℝ N.row c)
      (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)
      α (radialGroundGain n α / α) hgain_ne
  have hphys_slot := (P_slot.original 0).angular.physical
    (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)
    ((P_slot.original 0).inside c hc t_0)
  have hcorank :
      Module.finrank ℝ (mixedStressPencil N.stress (N.row c)
        ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))).ker = 2 := by
    rw [hfreq_slot_eq]
    have hsm : mixedStressPencil N.stress (N.row c) (α • src.chart (1, cell.angle pt_cell)) =
        α • mixedStressPencil N.stress (N.row c) (src.chart (1, cell.angle pt_cell)) := by
      ext v q; simp [mixedStressPencil, mixedStressCovector, map_smul, smul_eq_mul]
    have hker_eq : (α • mixedStressPencil N.stress (N.row c) (src.chart (1, cell.angle pt_cell))).ker =
        (mixedStressPencil N.stress (N.row c) (src.chart (1, cell.angle pt_cell))).ker := by
      ext v; simp [LinearMap.mem_ker, smul_eq_zero, hα_pos.ne']
    rw [hsm, hker_eq]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hinc, _⟩ := hworks_ball c (hP_sub_ball hc)
    have hpt_in : pt_cell ∈ cell.guard := by
      have hi := hinside_ang c hc ⟨u_ang, hu_mem⟩
      simpa only [G_ang, frozen_purchased_angular_field, frozen_mean_point, pt_cell, rawJet, offset] using hi.2
    obtain ⟨hdom, _, hiff⟩ := hinc pt_cell hpt_in
    exact ((hiff (cell.angle pt_cell) hdom).mpr rfl).1
  have hfinK : Module.finrank ℝ (N.row c).ker = n := by
    have h1 := ((P_slot.graph.fiberEquiv c (P_slot.inGraph hc)).symm.trans P_slot.coordinates).toLinearEquiv.finrank_eq
    have h2 : Module.finrank ℝ (CriticalEmbedding.E n) = n := finrank_euclideanSpace_fin
    linarith
  have hT_spec :=
    mixedStressRangeSection_spec_of_nativePhysicalSampleAt N.stress (N.metric c) P_slot.basis
      (N.row c) (fderiv ℝ N.row c)
      ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
      ((P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
      ((P_slot.original 0).angular.left (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
      ((P_slot.original 0).angular.hessian (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
      hfinK hcorank hphys_slot
  have hT_norm : ∀ r_d : StrongDual ℝ (N.row c).ker,
      ‖mixedStressRangeSection N.stress (N.row c)
        ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)) r_d‖ ≤
        B_comp * ‖r_d‖ := by
    intro r_d
    have h1 := (mixedStressRangeSection N.stress (N.row c)
      ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))).le_opNorm r_d
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg r_d))
    rw [hfreq_slot_eq]
    exact hbd_slot.2.2.2.2.2.2.2
  have hgram_slot :
      let field := P_slot.original 0
      let pt := (c, field.offset c + P_slot.samplingRadius • t_0.val)
      let pair := nativePhysicalPair N.stress (N.metric c) P_slot.basis (N.row c)
        (fderiv ℝ N.row c) (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
      let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian pt)) pair.1
      (1 + ordinaryPrimitiveGramPrice 2 U) * (1 + Neon2SlotConditioningAlgebra.ordinaryPhysicalRowPrice 2 U) ^ 2 *
        (1 + (2 * |spectralMinus (gramCross U) (gramDet U)|)⁻¹) ≤ B_gram := by
    have h1 := ordinaryGramPrice_le_gramPriceMajorant
      ((P_slot.original 0).angular.hessian (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
      (nativePhysicalPair N.stress (N.metric c) P_slot.basis (N.row c) (fderiv ℝ N.row c)
        ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
        ((P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
        ((P_slot.original 0).angular.left (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))).1
      (nativePhysicalPair N.stress (N.metric c) P_slot.basis (N.row c) (fderiv ℝ N.row c)
        ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
        ((P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
        ((P_slot.original 0).angular.left (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))).2
      hphys_slot.2.2.1 hphys_slot.2.2.2.1 hphys_slot.2.2.2.2.1
    refine h1.trans ?_
    rw [hpair_eq]
    have hsc : phaseRowGram
        (nativePhysicalPair N.stress met eb (N.row c) (fderiv ℝ N.row c)
          (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)).1
        (α • (nativePhysicalPair N.stress met eb (N.row c) (fderiv ℝ N.row c)
          (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)).2) =
        α • phaseRowGram
          (nativePhysicalPair N.stress met eb (N.row c) (fderiv ℝ N.row c)
            (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)).1
          (nativePhysicalPair N.stress met eb (N.row c) (fderiv ℝ N.row c)
            (src.chart (1, cell.angle pt_cell)) (cell.right pt_cell) (cell.left pt_cell)).2 := by
      unfold phaseRowGram
      simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul,
        ← smul_sub, smul_comm]
    rw [hsc]
    exact hbd_slot.2.2.2.2.2.2.1
  have hcond : RadialSlotConditioningData P_slot 0 c hc t_0 ε floor cap_ang B_gram B_comp B_left :=
    { std := rfl
      hsep := hratio_slot_eq.symm ▸ hsep
      hgauss := by
        rw [hhess_eq]
        exact ⟨hbd_slot.1, hbd_slot.2.1, hbd_slot.2.2.1⟩
      hcorank := hcorank
      hgram := hgram_slot
      T_comp := mixedStressRangeSection N.stress (N.row c)
        ((P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val))
      hT_spec := hT_spec
      hT_norm := hT_norm
      hleft := by rw [hleft_eq]; exact hbd_slot.2.2.2.2.2.1 }
  refine ⟨P_slot, t_0, rfl, rfl, rfl, hfreq_slot_eq, hratio_slot_eq, ⟨hcond⟩, ?_, ?_⟩
  · rw [hfreq_slot_eq]; exact hbd_slot.2.2.2.1
  · rw [hright_eq]; exact hbd_slot.2.2.2.2.1

/-- **UNCONDITIONAL STAGE-A/B `RadialSlotConditioningData` DISCHARGE
(`slotInverseConditioning_of_halfRadius_radial_room_trace`)**:
- **Stage A (`I_row`-independent!)**: produces positive `(floor, cap_ang, freq, Bβ, B_left)` from
  `cbk` alone (so `dbl`, `hgrade`, `P_req`, `L₂`, `J₂` are chosen before `I_row = K_reader stage`!).
- **Stage B/C (`∀ I_row ≥ 0`)**: produces positive `(B_gram, B_comp)` such that for every reached
  radial room `R : OriginalSpatialSiteRoom` with `trace : OriginalRadialRoomTrace bank R true`,
  `paid : PurchasedNormalRowBounds R.normal (registeredStressCoordinateMetric n) ord R.packet.window t_row B_row I_row`,
  slot `j_R : Fin R.packet.count`, center `c ∈ R.packet.window`, draw `θ : R.packet.sheetBody j_R`,
  and Joint-LLL spectral separation `hsep : SpectralSeparated (R.packet.fieldRatio j_R c θ) ε`,
  constructs an explicit 1-slot `MaterialHaarRoom` `P_slot` on `R.normal` (`window = R.packet.window`,
  `basis = eb`, `samplingRadius = R.packet.samplingRadius`) and draw `t_0` satisfying:
  1. exact frequency match with `R.packet.original j_R` at `θ`,
  2. exact `fieldRatio` match `P_slot.fieldRatio 0 c t_0 = R.packet.fieldRatio j_R c θ`,
  3. `RadialSlotConditioningData P_slot 0 c (hwin.symm ▸ hc) t_0 ε floor cap_ang B_gram B_comp B_left`,
  4. `‖frequency‖ ≤ freq` and `‖right‖ ≤ Bβ`! -/
theorem slotInverseConditioning_of_halfRadius_radial_room_trace
    {n : ℕ} {M «ι» : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M] [Fintype «ι»]
    {atlas : BufferedScalarAtlas «ι» n M} {g : Reference.Draft.Metric n M}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ ↦ 0)}
    {m : Incidence.MasterGroup.MasterChoices n} {ρ sf : Incidence.OldRows.OldLine n → M → ℝ}
    {θ_ang : Fin 2 → M → ℝ} {d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε₀ δ : ℝ} {C : Matrix (Fin (Incidence.FundedInventory.count n)) (Fin (Incidence.FundedInventory.colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ}
    {f : M → ReferenceAmbient n} {orderₚ : ℕ} {radius₁ : ℝ}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)} {w_a : (Incidence.OldRows.OldLine n) → M × ℝ → ℝ}
    {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ_ang d ds ε₀ δ C code (f := f) (orderₚ := orderₚ)
      radius₁ w_a B}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := f) weight weak}
    {names : Fin (criticalDim n - n) ≃ Fin («D».beforePulse + 1) ⊕ (Unit ⊕ Fin (criticalDim n - n))}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι» → M}
    {laws : (i : «ι») → (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)) → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : (i : «ι») → (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)) → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (q := q) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis laws bodies r)
    (hr : 0 < r)
    (cp : ∀ i : «ι», ContinuousOn
      (fun p : HeldChartMark (CriticalEmbedding.E n) (n / 20) × StressCoordinateModel n ↦
        nominalShape (spray := spray) (q := q) (fields := fields) (g := g) j₀ basis₀ (chart i) p.1)
      (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)))
    (ca : ∀ i : «ι», ContinuousOn
      (fun p : HeldChartMark (CriticalEmbedding.E n) (n / 20) × StressCoordinateModel n ↦
        nominalJet (spray := spray) (q := q) (fields := fields) (g := g) j₀ basis₀ (chart i) p.1)
      (unitShell basis₀ (chart i) (originalCutoffBody atlas chart i)))
    (isHaar : ∀ i l k, (laws i l k).IsAddHaarMeasure)
    (compact : ∀ i l k, IsCompact (bodies i l k))
    (massPos : ∀ i l k, 0 < laws i l k (bodies i l k)) :
    let book := halfRadiusTemplates cbk hr
    let met := registeredStressCoordinateMetric n
    let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    ∃ floor cap_ang freq Bβ B_left : ℝ,
      0 < floor ∧ 0 < cap_ang ∧ 0 < freq ∧ 0 < Bβ ∧ 0 < B_left ∧
      ∀ (I_row : ℝ), 0 ≤ I_row →
        ∃ B_gram B_comp : ℝ, 0 < B_gram ∧ 0 < B_comp ∧
          ∀ {δ₁ : ℝ} {hδ : 0 < δ₁} {hsmall : δ₁ ≤ r / 2}
            (bank : book.Anchors δ₁ hδ hsmall)
            {i : «ι»} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {xm : M} {a : ℝ}
            (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i j₀ met
              (nativeRadialLaws (laws i)) (nativeRadialBodies (bodies i)) a xm)
            (trace : OriginalRadialRoomTrace (δ₁ := δ₁) bank R true)
            {ord : ℕ} {t_row B_row : ℝ}
            (paid : PurchasedNormalRowBounds R.normal met ord R.packet.window t_row B_row I_row)
            (j_R : Fin R.packet.count) (c : CriticalEmbedding.E n) (hc : c ∈ R.packet.window)
            (θ : nativeRadialBodies (bodies i) (R.packet.sheet j_R) (R.packet.arity j_R))
            {ε : ℝ}, 0 < ε →
            Endpoint.SpectralSeparated (R.packet.fieldRatio j_R c θ) ε →
            ∃ (P_slot : MaterialHaarRoom (nativeRadialLaws (laws i)) (nativeRadialBodies (bodies i)) R.normal R.center)
              (t_0 : nativeRadialBodies (bodies i) (P_slot.sheet 0) (P_slot.arity 0))
              (hwin : P_slot.window = R.packet.window),
              P_slot.basis = eb ∧
              P_slot.samplingRadius = R.packet.samplingRadius ∧
              (P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
                (R.packet.original j_R).frequency (c, (R.packet.original j_R).offset c + R.packet.samplingRadius • θ.val) ∧
              P_slot.fieldRatio 0 c t_0 = R.packet.fieldRatio j_R c θ ∧
              Nonempty (RadialSlotConditioningData P_slot 0 c (hwin.symm ▸ hc) t_0 ε
                floor cap_ang B_gram B_comp B_left) ∧
              ‖(P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)‖ ≤ freq ∧
              ‖(P_slot.original 0).angular.right (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val)‖ ≤ Bβ := by
  classical
  intro book met eb
  have hmet_pos : ∀ w : StressCoordinateModel n, w ≠ 0 → 0 < met w w :=
    registeredStressCoordinateMetric_positive n
  obtain ⟨floor, cap_ang, freq, Bβ, B_left, hfl, hcap, hfr, hbb, hbl, hbookA, hbookB⟩ :=
    exists_prestate_book_slot_conditioning_bounds cbk hr hmet_pos cp ca compact
  refine ⟨floor, cap_ang, freq, Bβ, B_left, hfl, hcap, hfr, hbb, hbl, ?_⟩
  intro I_row hI0
  obtain ⟨B_gram, B_comp, hbg, hbc, hbook_I⟩ := hbookB I_row hI0
  refine ⟨B_gram, B_comp, hbg, hbc, ?_⟩
  intro δ₁ hδ hsmall bank i site xm a R trace ord t_row B_row paid j_R c hc θ ε _hε hsep
  obtain ⟨y, N, P, hx, stamp, kernel, frames, menu, receipt, labels, hcenter, hnormal,
      _, hwin_eq, _, _, hfields⟩ := trace
  subst hcenter
  subst hnormal
  obtain ⟨j, rfl⟩ := labels.surjective j_R
  obtain ⟨hrec_ne⟩ := receipt.1
  have hreg_win := receipt.2.1
  obtain ⟨read, _, _, hratio_whole, _⟩ := hfields j
  have hcP : c ∈ P.window := hwin_eq ▸ hc
  let l_idx : bank.Label i true := (menu.index j).val
  let fz : book.Address i true := bank.frozen l_idx
  obtain ⟨obs, hobs_mem, hreg_dist⟩ := hreg_win j
  let live : book.Address i true := bank.matched l_idx obs hobs_mem
  let T_tmpl := book.template i true fz.room
  let cell := T_tmpl.cell fz.center
  let src := T_tmpl.source fz.center.val
  let baseₗ := fz.haarSheet (registry := book)
  let Bdy := bodies i baseₗ cell.d
  let box := hrec_ne.box j
  have hP_sub_ball : P.window ⊆ Metric.ball y (hrec_ne.radius j) :=
    ((hrec_ne.contains_iff bank hx stamp kernel frames P.window).mp Subset.rfl).2.2 j
  obtain ⟨_, _, hpaidScale, _, hop_guard, hsm_guard, _⟩ := T_tmpl.paid fz.center
  have ha_pos : 0 < P.samplingRadius := P.radius_pos
  have ha_le_half : P.samplingRadius ≤ r / 2 := menu.radius.le.trans menu.scale_le
  have ha_scale : P.samplingRadius ≤ cell.scale := ha_le_half.trans hpaidScale
  let stem := (fz.mark, fz.action)
  let rawJet := frozen_mean_jet R.normal stem
  have hstressEq : R.normal.stress = j₀ := R.tensor_eq
  have hmetEq : ∀ z, R.normal.metric z = met := fun z ↦ congrFun R.metric_eq z
  let mark_ang : CriticalEmbedding.E n → Bdy → MeanAngularMark n :=
    OriginalTerminalTemplates.Address.haarMarkAtScale (registry := book) (addr := fz) (N := R.normal)
      P.samplingRadius
  have hmark_ang (z : CriticalEmbedding.E n) (t : Bdy) :
      let jet := frozen_mean_jet R.normal stem z
      let node := (jet, cell.sectionPoint jet + P.samplingRadius • t.val)
      let damp := markHessianForm (cell.hessian node) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      mark_ang z t = R.normal.complexColumnMark z (src.chart (1, cell.angle node))
        (cell.right node 0) (cell.right node 1) (nativeGaussianMass damp) := by
    dsimp only [mark_ang, OriginalTerminalTemplates.Address.haarMarkAtScale]
    simp only [one_mul, mul_one]
  obtain ⟨hmass_ang, _, hreg_ang_ball, hint_ang_ball⟩ :=
    fz.haar_gaussian_field_with_pair_at_scale (registry := book) (N := R.normal)
      hmet_pos hstressEq (isHaar i) (compact i) (massPos i)
      y (hrec_ne.direction j) (hrec_ne.radius j) box P.samplingRadius ha_pos ha_le_half
  -- Map the draw `θ` into `(u_ang, s_rad)`
  let draw := read.symm θ
  let key := nativeRadialAngularKey _ draw
  let u_ang : NativeMarkSource 96 cell.d := menu.sourceAngle bank hx stamp kernel frames j key.val
  have hu_mem : u_ang ∈ Bdy := menu.sourceAngle_maps bank hx stamp kernel frames j key.property
  let s_rad : ℝ := (nativeRadialSourceSplit (P.arity j) draw.val).2
  have hs_mem : s_rad ∈ nativeRadialInterval := draw.property.2
  let α := 1 + P.samplingRadius * (s_rad + 1 / 2)
  have hα_in : α ∈ Icc (1 : ℝ) (1 + r / 2) := by
    have hlo : -(1 / 2 : ℝ) ≤ s_rad := hs_mem.1
    have hhi : s_rad ≤ 1 / 2 := hs_mem.2
    constructor <;> nlinarith [ha_pos, ha_le_half]
  -- Apply pre-state Stage-A and Stage-B book conditioning bounds at `live`!
  have hraw_dist : _root_.dist (rawJet c) ((live.mark, live.action), live.nominalJetPair book) ≤ r / 2 :=
    (hreg_dist c hcP).le
  have hraw_inv : ∃ R_inv : CriticalEmbedding.E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
      (rawJet c).2.1.comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)) ∧
        ‖R_inv‖ ≤ I_row := by
    refine ⟨metricRowRightInverse met (R.normal.row c), ?_, (paid.1 c hc).2.2.1⟩
    exact ContinuousLinearMap.ext fun w ↦ (paid.1 c hc).2.1 w
  have hbdA := hbookA i true live (rawJet c) hraw_dist
    P.samplingRadius ⟨ha_pos.le, ha_le_half⟩ u_ang hu_mem α hα_in
  have hbdB := hbook_I i true live (rawJet c) hraw_dist hraw_inv
    P.samplingRadius ⟨ha_pos.le, ha_le_half⟩ u_ang hu_mem α hα_in
  have hbd_slot :=
    ⟨hbdA.1, hbdA.2.1, hbdA.2.2.1, hbdA.2.2.2.1, hbdA.2.2.2.2.1, hbdA.2.2.2.2.2, hbdB.1, hbdB.2⟩
  -- Spectral separation transfers directly from `R.packet.fieldRatio` to `fz.ordinaryRatio`
  have hratio_R : R.packet.fieldRatio (labels j) c θ =
      nativePhysicalRatio j₀ met eb (R.normal.row c) (fderiv ℝ R.normal.row c)
        (src.chart (1, cell.angle (rawJet c, cell.sectionPoint (rawJet c) + P.samplingRadius • u_ang)))
        (cell.right (rawJet c, cell.sectionPoint (rawJet c) + P.samplingRadius • u_ang))
        (cell.left (rawJet c, cell.sectionPoint (rawJet c) + P.samplingRadius • u_ang))
        (cell.hessian (rawJet c, cell.sectionPoint (rawJet c) + P.samplingRadius • u_ang)) := by
    rw [hratio_whole.1 c hcP θ, menu.fieldRatio_eq bank hx stamp kernel frames j c (hmetEq c)]
    rfl
  obtain ⟨P_slot, t_0, hwin_P, hbasis_eq, hrad_P, hfreq_slot_eq, hratio_slot_eq, ⟨hcond_P⟩, hfreq_bd, hright_bd⟩ :=
    radialSlotRoom_of_address_box R.normal hstressEq cell src stem (laws i) (bodies i) baseₗ
      (isHaar i baseₗ cell.d) (compact i baseₗ cell.d) y (hrec_ne.radius j) box.1 box.2.1
      hop_guard hsm_guard (fun z hz ↦ (box.2.2 z hz).1)
      P.window P.openWindow P.atCenter P.graph P.coordinates P.inGraph P.inDomain hP_sub_ball
      P.samplingRadius ha_pos ha_scale mark_ang hmark_ang hmass_ang hreg_ang_ball
      (fun z hz ↦ (hint_ang_ball z hz).1) c hcP (hmetEq c) u_ang hu_mem s_rad hs_mem
      (hratio_R ▸ hsep) hbd_slot
  have hwin : P_slot.window = R.packet.window := hwin_P.trans hwin_eq.symm
  have hrad_eq : P_slot.samplingRadius = R.packet.samplingRadius := by
    have h1 := menu.radius
    have h2 : R.packet.samplingRadius = a := R.sample_eq
    exact hrad_P.trans (h1.trans h2.symm)
  have hfreq_match :
      (P_slot.original 0).frequency (c, (P_slot.original 0).offset c + P_slot.samplingRadius • t_0.val) =
        (R.packet.original (labels j)).frequency
          (c, (R.packet.original (labels j)).offset c + R.packet.samplingRadius • θ.val) := by
    have h1 := hratio_whole.2.2 c hcP θ
    have h2 := menu.sheet_gaussian_at_shift bank hx stamp kernel frames j c (hmetEq c) P.samplingRadius key.val 1
    have hold_freq : (P.original j).frequency (c, (P.original j).offset c + P.samplingRadius • key.val) =
        src.chart (1, cell.angle (rawJet c, cell.sectionPoint (rawJet c) + P.samplingRadius • u_ang)) := by
      simpa only [MaterialHaarRoom.sheetPolynomial, one_smul] using congrArg Prod.fst h2
    rw [h1, hold_freq, hfreq_slot_eq]
  have hratio_match : P_slot.fieldRatio 0 c t_0 = R.packet.fieldRatio (labels j) c θ :=
    hratio_slot_eq.trans hratio_R.symm
  refine ⟨P_slot, t_0, hwin, hbasis_eq, hrad_eq, hfreq_match, hratio_match, ?_, hfreq_bd, hright_bd⟩
  exact ⟨hcond_P⟩

end RadialRoomTraceConditioning

end CriticalEmbedding.Feedback.Neon2SlotConditioningClosure
end
