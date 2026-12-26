import CriticalEmbedding.Coefficients.NativeElectionRegisteredRoomPairCost
import CriticalEmbedding.Feedback.Neon2TwoPartitionTemplateData

/-!
# Half-`β` Registered-Pencil Moment Word Cost (`Neon2TwoPartitionHalfWordCostCore`)

Standalone, minimal-dependency core slice proving the half-`β` (`rH * h ^ (par.β / 2)`)
fine-normalized registered-pencil word cost for ANY `OriginalTerminalTemplates` book `bookH`
and anchor bank `bank`, completely decoupled from `twoPartitionHalfRadius` and
`twoPartition_abstract_convert_cell_bound`.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1200000
set_option profiler true
set_option profiler.threshold 500
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

open Set Function Filter Bundle Manifold Matrix Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

open CriticalEmbedding CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open SignedPencils.P04 Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance

end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

attribute [local irreducible]
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalUnitChartCore
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nominalPacketDerivative
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.Continuation.retainedPlaneExponent
  CriticalEmbedding.Incidence.codeDimension
  CriticalEmbedding.Incidence.groupCount
  CriticalEmbedding.Incidence.siteColorBound
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitJet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ReferenceOutputRoom.SamplingTemplate.nominatedShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.OriginalRadialRoomTrace.registered_sheet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.OriginalTerminalTemplates.Address.directionAt
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.frozen_mean_jet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRegisteredPencilMatrix
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRadialSourceSplit
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.radialMomentCommonRead
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.radialMomentHaar
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.radialOtherSheetMass
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRadialBodies
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRadialLaws
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.materialSheetKey
  CriticalEmbedding.Endpoint.compactMaterialHaar
  GlobalEmbedding.Upgrade.rankQKernelGraph

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

private local instance nativeRadialLaw_volume_haar (k : ℕ) :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

variable {«D» raw z m ρ sf θ d ds ε δ C code g weight weak fields}
variable {B spray q}

variable {L : Type v} [Fintype L] (atlas : BufferedScalarAtlas L n M)
variable {atlas}
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)

section HalfBetaWordCost

variable {names}

open scoped NNReal
open GlobalEmbedding.Upgrade Metric MeasureTheory

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : Vg ≃L[ℝ] StrongDual ℝ Vg} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {rH δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ rH}
  {bookH : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
    (fields := fields) j₀ basis₀ chart met eb
    (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
    (fun _ _ k => nativeSamplingUnitBall k) rH}
  (bank : bookH.Anchors δ₁ δpos δsmall)

local notation "momentCore" idx:arg =>
  nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
    B q (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx:arg => (fun (_ : momentCore idx) k => (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx:arg => (fun (_ : momentCore idx) k => nativeSamplingUnitBall k)

private lemma vec_shift_smul_comm_hwc {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s v₁ v₁' v₂ v₂' : V} {c₁ c₂ a₁ a₁' a₂ a₂' : ℝ}
    (hv₁ : v₁ = v₁') (hv₂ : v₂ = v₂') (ha₁ : a₁ = a₁') (ha₂ : a₂ = a₂') :
    s + c₁ • (a₁ • v₁) + c₂ • (a₂ • v₂) = s + (a₁' * c₁) • v₁' + (a₂' * c₂) • v₂' := by
  subst hv₁; subst hv₂; subst ha₁; subst ha₂
  rw [smul_smul, smul_smul, mul_comm c₁ a₁, mul_comm c₂ a₂]

private theorem apply_pair_price_of_paid_hwc
    {m₁ m₂ : ℕ} {H₁ H₂ : Type*}
    (sheet₁ : Fin m₁ → H₁) (sheet₂ : Fin m₂ → H₂)
    (actual₁ arity₁ : Fin m₁ → ℕ) (actual₂ arity₂ : Fin m₂ → ℕ)
    (shape₁ : actual₁ = fun j => arity₁ j + 1) (shape₂ : actual₂ = fun k => arity₂ k + 1)
    (j : Fin m₁) (k : Fin m₂)
    {k₁ : radialMomentBody arity₁ → nativeRadialBodies (fun (_ : H₁) a => nativeSamplingUnitBall a) (sheet₁ j) (actual₁ j)}
    {k₂ : radialMomentBody arity₂ → nativeRadialBodies (fun (_ : H₂) a => nativeSamplingUnitBall a) (sheet₂ k) (actual₂ k)}
    (hk₁ : k₁ = materialSheetKey actual₁ (fun l => nativeRadialBodies (fun (_ : H₁) a => nativeSamplingUnitBall a) (sheet₁ l) (actual₁ l)) j ∘
      radialMomentCommonRead sheet₁ actual₁ arity₁ shape₁)
    (hk₂ : k₂ = materialSheetKey actual₂ (fun l => nativeRadialBodies (fun (_ : H₂) a => nativeSamplingUnitBall a) (sheet₂ l) (actual₂ l)) k ∘
      radialMomentCommonRead sheet₂ actual₂ arity₂ shape₂)
    {ν₁ : Measure (nativeRadialBodies (fun (_ : H₁) a => nativeSamplingUnitBall a) (sheet₁ j) (actual₁ j) ×
      nativeRadialBodies (fun (_ : H₂) a => nativeSamplingUnitBall a) (sheet₂ k) (actual₂ k))}
    {event : Set (nativeRadialBodies (fun (_ : H₁) a => nativeSamplingUnitBall a) (sheet₁ j) (actual₁ j) ×
      nativeRadialBodies (fun (_ : H₂) a => nativeSamplingUnitBall a) (sheet₂ k) (actual₂ k))}
    {rhs : ℝ}
    (hν : ν₁ = (compactMaterialHaar (nativeRadialBodies (fun (_ : H₁) a => nativeSamplingUnitBall a) (sheet₁ j) (actual₁ j))
      (nativeRadialLaws (fun (_ : H₁) a => (volume : Measure (NativeMarkSource 96 a))) (sheet₁ j) (actual₁ j))).prod
      (compactMaterialHaar (nativeRadialBodies (fun (_ : H₂) a => nativeSamplingUnitBall a) (sheet₂ k) (actual₂ k))
      (nativeRadialLaws (fun (_ : H₂) a => (volume : Measure (NativeMarkSource 96 a))) (sheet₂ k) (actual₂ k))))
    (hpaid : ν₁.real event ≤ rhs) :
    ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real (Prod.map k₁ k₂ ⁻¹' event) ≤
    ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) * rhs := by
  subst hk₁
  subst hk₂
  have hproj := material_radial_moment_pair_price sheet₁ sheet₂ actual₁ arity₁ actual₂ arity₂ shape₁ shape₂ j k event
  rw [← hν] at hproj
  exact hproj.trans (mul_le_mul_of_nonneg_left hpaid
    (mul_nonneg (ENNReal.toReal_nonneg (a := radialOtherSheetMass arity₁ j))
      (ENNReal.toReal_nonneg (a := radialOtherSheetMass arity₂ k))))

private theorem rows_eq_of_eq_hwc {n : ℕ} {Idx : Type*} {S : Type} {F : Type*}
    {f : Idx → F → Fin n → S} {u₁ u₂ : Idx} {B₁ B₂ : F}
    (hu : u₁ = u₂) (hB : B₁ = B₂) : f u₁ B₁ = f u₂ B₂ := by
  subst hu; subst hB; rfl

private theorem abs_det_iff_of_pencil_eq_hwc {n : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {dual₁ dual₂ : Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n))}
    {rows₁ rows₂ : Fin n → S} {v₁ v₂ : StrongDual ℝ (CriticalEmbedding.E n)} {t₁ t₂ : ℝ}
    (hd : dual₁ = dual₂) (hrows : rows₁ = rows₂) (hv : v₁ = v₂) (ht : t₁ = t₂) :
    (|(nativeRegisteredPencilMatrix j₀ dual₁ rows₁ v₁).det| ≤ t₁) ↔
    (|(nativeRegisteredPencilMatrix j₀ dual₂ rows₂ v₂).det| ≤ t₂) := by
  subst hd
  subst hrows
  subst hv
  subst ht
  rfl

/-- Half-`β` (`rH * h ^ (par.β / 2)`) fine-normalized registered-pencil moment word cost on any
`OriginalTerminalTemplates` book `bookH` and anchor bank `bank`, keeping the exact two-band
determinant threshold `gain * h ^ par.detLoss` and LLL pair cost exponent. -/
theorem twoPartition_halfBeta_word_cost_registered_pencil
    (windows : ∀ i side room, (bookH.template i side room).QuadraticWindows)
    (rpH : 0 < rH) (spatial : 2 ≤ n) :
    let Idx := Σ i : L, Σ side : Bool, Σ room : bookH.rooms i side, (bookH.template i side room).centers
    let templ := fun u : Idx => bookH.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∃ β : Idx → Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃ rowBasis : (u : Idx) → Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀ inverseBound gain : ℝ, 0 ≤ inverseBound → 0 ≤ gain → ∃ fee > (0 : ℝ),
      ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h : ℝ, 0 < h → h ≤ 1 → h ^ (par.η / 2) < ε₀ →
      let radius := rH * h ^ (par.β / 2)
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i₁ i₂ : L} {xm₁ xm₂ : M}
        (R₁ : OriginalSpatialSiteRoom (h := qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂ : OriginalSpatialSiteRoom (h := qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₁ true)
        (tr₂ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₂ true) (j : Fin R₁.packet.count) (k : Fin R₂.packet.count),
      let A := tr₁.registered_sheet (anchors := bank) j
      let B₂ := tr₂.registered_sheet (anchors := bank) k
      ∀ z₁ ∈ R₁.packet.window, ∀ z₂ ∈ R₂.packet.window,
      ∀ (transport : StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model),
        ‖transport.symm.toContinuousLinearMap‖ ≤ inverseBound →
      ∀ (arity₁ : Fin R₁.packet.count → ℕ) (arity₂ : Fin R₂.packet.count → ℕ)
        (shape₁ : R₁.packet.arity = fun j => arity₁ j + 1) (shape₂ : R₂.packet.arity = fun j => arity₂ j + 1),
      ∀ {Key : Type*} [DecidableEq Key] (word : Key →₀ ℤ) (fine : Key → Bool),
        (∑ l ∈ word.support, |(word l : ℝ)|) ≤ 4 → ∀ a ∈ word.support, ∀ b ∈ word.support, a ≠ b →
        let wave := fun t : Bool => if t then h ^ (blockExponent stage + 2 * par.β) else h ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        let raw₁ := frozen_mean_jet R₁.normal (A.frozen.mark, A.frozen.action) z₁
        let raw₂ := frozen_mean_jet R₂.normal (B₂.frozen.mark, B₂.frozen.action) z₂
        let idx : Idx := ⟨i₁, true, A.live.room, A.live.center⟩
        let rows : Fin n → Vg := fun l => rankQKernelGraph ((templ idx).nominatedShape idx.2.2.2) raw₁.2.1 (rowBasis idx l)
        let angle₁ := radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂ := radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁ := fun θ : radialMomentBody arity₁ =>
          let u := nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • A.live.directionAt (book := bookH) raw₁ radius u.1
        let f₂ := fun θ : radialMomentBody arity₂ =>
          let u := nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • transport (B₂.live.directionAt (book := bookH) raw₂ radius u.1)
        ∀ shift : StrongDual ℝ Model,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(nativeRegisteredPencilMatrix j₀ (β idx) rows
              (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ gain * h ^ par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
              (fee * h ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  intro Idx templ
  have hcost :=
    OriginalTerminalTemplates.registered_room_pair_cost (book := bookH) (anchors := bank)
      windows (fun _ _ _ => inferInstance) (fun _ _ _ => nativeSamplingUnitBall_compact _) rpH spatial
  apply Exists.elim hcost; intro ε₀ hcost1
  apply Exists.elim hcost1.2; intro m₀ hcost2
  apply Exists.elim hcost2; intro d₀ hcost3
  have hcost4 := hcost3.2.2
  apply Exists.elim hcost4.2; intro β₀ hcost5
  apply Exists.elim hcost5; intro basis menu
  refine ⟨ε₀, hcost1.1, m₀, d₀, hcost3.1, hcost3.2.1, ?_⟩
  intro exponent
  refine ⟨hcost4.1, β₀, basis, ?_⟩
  intro inverseBound gain nonneg gainNonnegative
  apply Exists.elim (menu inverseBound gain nonneg gainNonnegative); intro fee hfee
  refine ⟨fee, hfee.1, ?_⟩
  have applyPrice := hfee.2
  intro stage par h hp one thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂
    z₁ h₁ z₂ h₂ transport hL arity₁ arity₂ shape₁ shape₂ Key inst word fine _mass a ha b hb _different
    wave coeff raw₁ raw₂ idx rows angle₁ angle₂ f₁ f₂ shift
  let ρ₀ := h ^ (2 * par.β)
  have hCoeffFloor (l : Key) (hl : l ∈ word.support) : ρ₀ ≤ |coeff l| := by
    have hml : (1 : ℝ) ≤ |(word l : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hl)
    dsimp only [coeff, wave, ρ₀]
    cases fine l
    · have hdiv : h ^ (blockExponent stage + 2 * par.β) / h ^ (blockExponent stage) = h ^ (2 * par.β) := by
        rw [← Real.rpow_sub hp]; congr 1; ring
      simp only [Bool.false_eq_true, ↓reduceIte, hdiv, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) hml
    · simp only [↓reduceIte, div_self (Real.rpow_pos_of_pos hp _).ne', mul_one]
      exact (Real.rpow_le_one hp.le one (by linarith only [par.beta_pos])).trans hml
  have paid := applyPrice stage (halfBetaFeedbackPar par) h hp one thin R₁ R₂ tr₁ tr₂ j k z₁ h₁ z₂ h₂ transport hL
    shift (coeff a) (coeff b) ρ₀ (Real.rpow_pos_of_pos hp _) (hCoeffFloor a ha) (hCoeffFloor b hb)
  have hPaidMono : fee * h ^ (exponent * (halfBetaFeedbackPar par).η - 2 * (d₀ : ℝ) * (halfBetaFeedbackPar par).β) ≤
      fee * h ^ (exponent * par.η - 2 * (d₀ : ℝ) * par.β) := by
    apply mul_le_mul_of_nonneg_left _ hfee.1.le
    apply Real.rpow_le_rpow_of_exponent_ge hp one
    have hd0 : (0 : ℝ) ≤ (d₀ : ℝ) := Nat.cast_nonneg d₀
    change exponent * par.η - 2 * (d₀ : ℝ) * par.β ≤ exponent * par.η - 2 * (d₀ : ℝ) * (par.β / 2)
    nlinarith only [hd0, par.beta_pos]
  let α := fun v : ℝ => 1 + radius * (v + 1 / 2)
  let key₁ := R₁.packet.key j ∘ angle₁
  let key₂ := R₂.packet.key k ∘ angle₂
  have hpre := apply_pair_price_of_paid_hwc R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k
    (k₁ := key₁) (k₂ := key₂) rfl rfl
    (congrArg₂ Measure.prod rfl rfl) (paid.trans hPaidMono)
  have power : gain * h ^ par.detLoss = gain * ρ₀ ^ n * h ^ (halfBetaFeedbackPar par).η := by
    dsimp only [ρ₀, halfBetaFeedbackPar, PhysicalFeedbackParameters.detLoss]
    rw [← Real.rpow_mul_natCast hp.le, mul_assoc gain, ← Real.rpow_add hp]
    congr 2
    ring
  refine (congrArg (((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real) ?_).le.trans hpre
  ext x
  refine abs_det_iff_of_pencil_eq_hwc ?_ ?_ ?_ power
  · rfl
  · funext l
    dsimp only [rows]
  · refine vec_shift_smul_comm_hwc ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · rfl

end HalfBetaWordCost

end CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
