import CriticalEmbedding.Coefficients.NativeMeasuredHaarMenuData
import CriticalEmbedding.Coefficients.NativeSpatialSiteRoom

/-!
# Anchor Product Mass Bounds (`NativeElectionProductMass`)

Modular zero-blocker slice extracted from `NativeElectionFlightSources.lean`
(`section PurchasedFlightSource` lines 616–689), decoupled from `NativeMeasuredSmoothedShape`
and `NativeMeasuredAnchoredGaussianJets` onto verified `NativeMeasuredHaarMenuData` and
`NativeSpatialSiteRoom`:
- `OriginalTerminalTemplates.Anchors.anchorSheetMass`
- `OriginalTerminalTemplates.Anchors.productMassBase`
- `OriginalTerminalTemplates.Anchors.productMassFee`
- `OriginalTerminalTemplates.Anchors.productMassBase_spec`
- `OriginalTerminalTemplates.Anchors.productMassFee_one`
- `OriginalTerminalTemplates.Anchors.HaarMenu.product_mass_bounds`
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
open CriticalEmbedding.Endpoint.InvoicePrimitives SliceCoordinates

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers SignedPencils.P04

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
  (height : M → CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse + 1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}

variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
variable {qFrame : ℕ} {names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Nrm" => normalSpace (I := IM) f
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section ProductMass

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : Vg ≃L[ℝ] StrongDual ℝ Vg} {eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : «ι» → M} {r : ℝ}
  {laws : (i : «ι») → nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
    B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i) → ∀ k, Measure (NativeMarkSource 96 k)}
  {bodies : (i : «ι») → nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
    B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i) → ∀ k, Set (NativeMarkSource 96 k)}
  {book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
    (fields := fields) j₀ basis₀ chart met eb laws bodies r} {δ₁ : ℝ} {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
  (anchors : book.Anchors δ₁ δpos δsmall)

/-- The unnormalised Haar mass of one purchased angular anchor. -/
def OriginalTerminalTemplates.Anchors.anchorSheetMass {i : «ι»} (key : anchors.Label i true) : ℝ :=
  let adr := anchors.frozen key
  let sheet := adr.haarSheet (registry := book)
  let arity := adr.haarArity (registry := book)
  (laws i sheet arity).real (bodies i sheet arity)

/-- The bound is chosen before the active subset, its observations and all
band widths. It includes the inverse masses used in the unused factors of
the common product law. -/
def OriginalTerminalTemplates.Anchors.productMassBase : ℝ :=
  1 + ∑ i : «ι», ∑ l : anchors.Label i true, max (anchors.anchorSheetMass l) (anchors.anchorSheetMass l)⁻¹

def OriginalTerminalTemplates.Anchors.productMassFee : ℝ :=
  anchors.productMassBase ^ (∑ i : «ι», Fintype.card (anchors.Label i true))

theorem OriginalTerminalTemplates.Anchors.productMassBase_spec :
    1 ≤ anchors.productMassBase ∧ ∀ i, ∀ l : anchors.Label i true,
      anchors.anchorSheetMass l ≤ anchors.productMassBase ∧ (anchors.anchorSheetMass l)⁻¹ ≤ anchors.productMassBase := by
  let weight := fun (i : «ι») (l : anchors.Label i true) =>
    max (anchors.anchorSheetMass l) (anchors.anchorSheetMass l)⁻¹
  have nn (i : «ι») (l : anchors.Label i true) : 0 ≤ weight i l :=
    (ENNReal.toReal_nonneg : 0 ≤ anchors.anchorSheetMass l).trans (le_max_left _ _)
  have each (i : «ι») : 0 ≤ ∑ l, weight i l := Finset.sum_nonneg (fun l _ => nn i l)
  have total : 0 ≤ ∑ i : «ι», ∑ l, weight i l := Finset.sum_nonneg (fun i _ => each i)
  have cap : anchors.productMassBase = 1 + ∑ i : «ι», ∑ l, weight i l := rfl
  rw [cap]
  refine ⟨by linarith, ?_⟩
  intro i l
  have one := Finset.single_le_sum (f := weight i) (fun l _ => nn i l) (Finset.mem_univ l)
  have two := Finset.single_le_sum (f := fun i => ∑ l, weight i l) (fun i _ => each i) (Finset.mem_univ i)
  have bd : weight i l ≤ 1 + ∑ i : «ι», ∑ l, weight i l := by linarith
  exact ⟨(le_max_left _ _).trans bd, (le_max_right _ _).trans bd⟩

theorem OriginalTerminalTemplates.Anchors.productMassFee_one : 1 ≤ anchors.productMassFee :=
  one_le_pow₀ anchors.productMassBase_spec.1

/-- Both the law used by the physical offset integral and the scalar
multiplying the selected intensity are controlled by the same finite book. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.product_mass_bounds
    {i : «ι»} {x : M} (hx : x ∈ (extChartAt IM (chart i)).source)
    (stamp : HeldChartMark Model (n / 20)) (ker : Set (Old x))
    (frame : (u : M) → CriticalEmbedding.E ((2 * n - 1) - n) ≃ₗᵢ[ℝ] Nrm u)
    {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ} {y : Model}
    {N : NormalMeanChart Vg qFrame F e σ} {packet : MaterialHaarRoom (laws i) (bodies i) N y}
    {angularScale : ℝ} (menu : anchors.HaarMenu hx stamp ker frame packet angularScale)
    (haar : ∀ j, (laws i (packet.sheet j) (packet.arity j)).IsAddHaarMeasure)
    (compact : ∀ j, IsCompact (bodies i (packet.sheet j) (packet.arity j))) :
    (compactMaterialHaar packet.commonBody packet.commonHaar).real univ ≤ anchors.productMassFee ∧
      ∀ j, (packet.density j : ℝ) ≤ anchors.productMassFee := by
  let mass := fun j : Fin packet.count => (laws i (packet.sheet j) (packet.arity j)).real
    (bodies i (packet.sheet j) (packet.arity j))
  have equal (j : Fin packet.count) : mass j = anchors.anchorSheetMass (menu.index j).val := by
    dsimp only [mass, OriginalTerminalTemplates.Anchors.anchorSheetMass]
    rw [menu.sheet_eq j, menu.arity_eq j]
  let base := anchors.productMassBase
  have cap := anchors.productMassBase_spec
  have hCountLe : packet.count ≤ ∑ j : «ι», Fintype.card (anchors.Label j true) :=
    (menu.count_le anchors hx stamp ker frame).trans
      (Finset.single_le_sum (f := fun j => Fintype.card (anchors.Label j true))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have bf (s : Finset (Fin packet.count)) (f : Fin packet.count → ℝ) (pos : ∀ j, 0 ≤ f j) (bd : ∀ j, f j ≤ base) :
      ∏ j ∈ s, f j ≤ anchors.productMassFee := by
    calc
      _ ≤ ∏ _j ∈ s, base := Finset.prod_le_prod₀ (fun j _ => pos j) (fun j _ => bd j)
      _ = base ^ s.card := by simp
      _ ≤ _ := pow_le_pow_right₀ cap.1 ((Finset.card_le_univ s).trans (by
        simpa only [Fintype.card_fin] using hCountLe))
  obtain ⟨whole, scales⟩ := packet.product_masses haar compact
  refine ⟨whole.le.trans (bf Finset.univ mass (fun _ => ENNReal.toReal_nonneg) (fun j => ?_)), ?_⟩
  · exact (equal j).le.trans (cap.2 i (menu.index j).val).1
  · intro j
    apply (scales j).le.trans (bf (Finset.univ.erase j) (fun k => (mass k)⁻¹)
      (fun _ => inv_nonneg.mpr ENNReal.toReal_nonneg) (fun k => ?_))
    rw [equal k]
    exact (cap.2 i (menu.index k).val).2

end ProductMass

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
