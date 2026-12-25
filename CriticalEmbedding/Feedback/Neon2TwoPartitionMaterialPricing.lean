import CriticalEmbedding.Feedback.Neon2TwoPartitionTemplateData
import CriticalEmbedding.Coefficients.NativeElectionRegisteredRoomPairCost
import CriticalEmbedding.Feedback.Neon2TwoPartitionDetPricing

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option profiler true
set_option profiler.threshold 500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.AngularPolynomial
open CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
open CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
open CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal
open CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
open CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Incidence.ActualCopies
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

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
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ReferenceOutputRoom.SamplingTemplate.nominatedShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.OriginalRadialRoomTrace.registered_sheet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.OriginalTerminalTemplates.Address.directionAt
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.frozen_mean_jet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRegisteredPencilMatrix
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRadialSourceSplit
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.radialMomentCommonRead
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.radialOtherSheetMass
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRadialBodies
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRadialLaws
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.materialSheetKey
  CriticalEmbedding.Endpoint.compactMaterialHaar
  CriticalEmbedding.Convergence.materialGridCenterMatrix

private theorem clm_norm_sub_le_of_dist_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : _root_.Dist.dist x y ≤ a) :
    ‖x - y‖ ≤ a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact hd.symm ▸ hxy

private theorem vec_shift_smul_comm_mp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s v₁ v₂ : V) (c₁ c₂ a₁ a₂ : ℝ) :
    s + c₁ • (a₁ • v₁) + c₂ • (a₂ • v₂) = s + (a₁ * c₁) • v₁ + (a₂ * c₂) • v₂ := by
  rw [smul_smul, smul_smul, mul_comm c₁ a₁, mul_comm c₂ a₂]

private theorem exists_finset_upper_mp {α : Type*} (s : Finset α) (f : s → ℝ)
    (hf : ∀ x : s, 0 ≤ f x) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : s, f x ≤ B :=
  ⟨∑ x ∈ s.attach, f x,
   Finset.sum_nonneg fun x _ => hf x,
   fun x => Finset.single_le_sum (fun y _ => hf y) (Finset.mem_attach s x)⟩

universe u v

/-! ## Section 1: Arbitrary-Halo Room & Lattice Count (`enlarged_cluster_grid_count_any_halo`) -/

/-! ## Section 3: Self-Contained Material-Center Determinant Conversion & Mixed Test Pricing -/

section MaterialCenterPricing

/-- Physical sheet frequency reading from the full cubature node (namespace-local copy). -/
def twoPartitionMomentFrequency
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    {i : L} {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h := qFrame) site i j₀ met
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)) radius xm}
    {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book := cbk) R j) (z₀ : E n)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k => arity k + 1)
    (node : radialMomentBody arity) : StrongDual ℝ (E n) :=
  let angle := radialMomentCommonRead R.packet.sheet R.packet.arity arity shape
  let u := nativeRadialSourceSplit _ (reading.take (R.packet.key j (angle node))).val
  let jet := frozen_mean_jet R.normal (reading.frozen.mark, reading.frozen.action) z₀
  (1 + radius * (u.2 + 1 / 2)) • reading.live.directionAt (book := cbk) jet radius u.1

theorem twoPartitionMomentFrequency_measurable
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    {i : L} {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h := qFrame) site i j₀ met
      (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g
          (originalCutoffBody atlas chart i)) k => nativeSamplingUnitBall k)) radius xm}
    {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book := cbk) R j) (z₀ : E n) (hz : z₀ ∈ R.packet.window)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k => arity k + 1) :
    Measurable (twoPartitionMomentFrequency reading z₀ arity shape) :=
  (reading.reference z₀ hz).2.2.1.comp ((materialSheetKey_continuous _ _ j).measurable.comp
    (radialMomentCommonRead R.packet.sheet R.packet.arity arity shape).measurable)

/-- Material-center determinant sublevel bound on a pair of original Haar sheets (namespace-local
replica of `registered_material_moment_word_cost`, avoiding importing `CriticalEmbedding.lean`). -/
theorem twoPartition_registered_material_moment_word_cost
    {n : ℕ} {M : Type u} {L : Type v} {S : Type} {F : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n) :
    let Idx := Σ i : L, Σ side : Bool, Σ room : cbk.rooms i side, (cbk.template i side room).centers
    let templ := fun u : Idx => cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧
      ∀ inverseBound gain : ℝ, 0 ≤ inverseBound → 0 ≤ gain → ∃ fee > (0 : ℝ),
      ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h : ℝ,
        0 < h → h ≤ 1 → h ^ (par.η / 2) < ε₀ →
      let radius := (r / 2) * h ^ par.β
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i₁ i₂ : L} {xm₁ xm₂ : M}
        (R₁ : OriginalSpatialSiteRoom (h := qFrame) site i₁ j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
            (originalCutoffBody atlas chart i₁)) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
            (originalCutoffBody atlas chart i₁)) k => nativeSamplingUnitBall k)) radius xm₁)
        (R₂ : OriginalSpatialSiteRoom (h := qFrame) site i₂ j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
            (originalCutoffBody atlas chart i₂)) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
            (originalCutoffBody atlas chart i₂)) k => nativeSamplingUnitBall k)) radius xm₂)
        (tr₁ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₁ true)
        (tr₂ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₂ true)
        (j : Fin R₁.packet.count) (k : Fin R₂.packet.count),
      let A := tr₁.registered_sheet (anchors := bank) j
      let B₂ := tr₂.registered_sheet (anchors := bank) k
      ∀ z₁ ∈ R₁.packet.window, ∀ z₂ ∈ R₂.packet.window,
      ∀ (transport : StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)),
        ‖transport.symm.toContinuousLinearMap‖ ≤ inverseBound →
      ∀ (arity₁ : Fin R₁.packet.count → ℕ) (arity₂ : Fin R₂.packet.count → ℕ)
        (shape₁ : R₁.packet.arity = fun j => arity₁ j + 1)
        (shape₂ : R₂.packet.arity = fun j => arity₂ j + 1),
      ∀ {Letter : Type*} [DecidableEq Letter] (word : Letter →₀ ℤ) (fine : Letter → Bool),
        (∑ l ∈ word.support, |(word l : ℝ)|) ≤ 4 → ∀ a ∈ word.support, ∀ b ∈ word.support, a ≠ b →
        let wave := fun t : Bool => if t then h ^ (blockExponent stage + 2 * par.β) else h ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        let raw₁ := frozen_mean_jet R₁.normal (A.frozen.mark, A.frozen.action) z₁
        let raw₂ := frozen_mean_jet R₂.normal (B₂.frozen.mark, B₂.frozen.action) z₂
        let angle₁ := radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂ := radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁ := fun θ : radialMomentBody arity₁ =>
          let u := nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u.1
        let f₂ := fun θ : radialMomentBody arity₂ =>
          let u := nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ (E n),
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ gain * h ^ par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
              (fee * h ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  intro Idx templ
  have hcost :=
    OriginalTerminalTemplates.registered_room_pair_cost
      (book := twoPartitionHalfRadius cbk rp) (anchors := bank)
      (fun i side room => (cbk.template i side room).quadraticWindows_smaller (windows i side room)
        (r / 2) (half_pos rp) (half_le_self rp.le))
      (fun _ _ _ => inferInstance) (fun _ _ _ => nativeSamplingUnitBall_compact _)
      (half_pos rp) spatial
  apply Exists.elim hcost; intro ε₀ hcost1
  have openThreshold := hcost1.1
  apply Exists.elim hcost1.2; intro order hcost2
  apply Exists.elim hcost2; intro dimension hcost3
  have po := hcost3.1
  have pd := hcost3.2.1
  have hcost4 := hcost3.2.2
  have positive := hcost4.1
  apply Exists.elim hcost4.2; intro registeredDual hcost5
  apply Exists.elim hcost5; intro rows charged
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁ - outputOrbitShape (u.2.2.1.val.shape (fun p =>
            nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
              B spray parameter (fun a x => (fields.2.1 a x).2) (chart u.1) j₀ (Prod.fst p))) w‖ ≤ r / 2 →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l => rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee * |(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee, hfee, works⟩ := twoPartition_registered_material_center_price (templ u)
        (windows _ _ _) u.2.2.2 full (by
          apply continuous_snd.continuousOn.clm_comp
          apply (u.2.2.1.val.continuousCarrier.clm_comp ((smoothShape u.1).mono u.2.2.1.val.subset)).comp
            continuous_fst.continuousOn
          exact fun _ hz => hz.1) dual (registeredDual u) basis (rows u)
      exact ⟨fee, hfee, fun w hw B₁ close _ => works w hw B₁ close⟩
    · exact ⟨1, le_rfl, fun _ _ _ _ onto frame _ =>
        (full (twoPartition_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  have costNN (i : L) (s : Bool) (room : cbk.rooms i s) (c : (cbk.template i s room).centers) :
      0 ≤ cost ⟨i, s, room, c⟩ := zero_le_one.trans (one ⟨i, s, room, c⟩)
  have hRoom (i : L) (s : Bool) (room : cbk.rooms i s) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ c : (cbk.template i s room).centers, cost ⟨i, s, room, c⟩ ≤ B :=
    exists_finset_upper_mp ((cbk.template i s room).centers)
      (fun c => cost ⟨i, s, room, c⟩) (costNN i s room)
  choose B_room hB_room_nn hB_room using hRoom
  have hSide (i : L) (s : Bool) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ room : cbk.rooms i s, B_room i s room ≤ B :=
    exists_finset_upper_mp (cbk.rooms i s) (B_room i s) (hB_room_nn i s)
  choose B_side hB_side_nn hB_side using hSide
  let B_chart (i : L) : ℝ := max (B_side i false) (B_side i true)
  have hB_chart_nn (i : L) : 0 ≤ B_chart i := le_trans (hB_side_nn i false) (le_max_left _ _)
  let conversion : ℝ := 1 + ∑ i : L, B_chart i
  have nn : 0 ≤ conversion :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hB_chart_nn i)
  have each (u : Idx) : cost u ≤ conversion := by
    rcases u with ⟨i, s, room, c⟩
    have h1 : cost ⟨i, s, room, c⟩ ≤ B_room i s room := hB_room i s room c
    have h2 : B_room i s room ≤ B_side i s := hB_side i s room
    have h3 : B_side i s ≤ B_chart i := by
      cases s
      · exact le_max_left _ _
      · exact le_max_right _ _
    have h4 : B_chart i ≤ ∑ j : L, B_chart j :=
      Finset.single_le_sum (fun j _ => hB_chart_nn j) (Finset.mem_univ i)
    exact (((h1.trans h2).trans h3).trans h4).trans (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1))
  refine ⟨ε₀, openThreshold, order, dimension, po, pd, ?_⟩
  intro exponent
  refine ⟨positive, ?_⟩
  intro inverseBound gain hi hg
  apply Exists.elim (charged inverseBound (conversion * gain) hi (mul_nonneg nn hg))
  intro fee hch
  have hfee := hch.1
  have paid := hch.2
  refine ⟨fee, hfee, ?_⟩
  intro stage par h hp hs thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ Letter decideLetter word fine _mass a ha b hb _distinct
    wave coeff raw₁ raw₂ angle₁ angle₂ f₁ f₂ frame shift
  let idx : Idx := ⟨i₁, true, A.live.room, A.live.center⟩
  let ρ₀ := h ^ (2 * par.β)
  have hCoeffFloor (l : Letter) (hl : l ∈ word.support) : ρ₀ ≤ |coeff l| := by
    have hml : (1 : ℝ) ≤ |(word l : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hl)
    dsimp only [coeff, wave, ρ₀]
    cases fine l
    · have hdiv : h ^ (blockExponent stage + 2 * par.β) / h ^ (blockExponent stage) = h ^ (2 * par.β) := by
        rw [← Real.rpow_sub hp]; congr 1; ring
      simp only [Bool.false_eq_true, ↓reduceIte, hdiv, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) hml
    · simp only [↓reduceIte, div_self (Real.rpow_pos_of_pos hp _).ne', mul_one]
      exact (Real.rpow_le_one hp.le hs (by linarith only [par.beta_pos])).trans hml
  have paidPair := paid stage par h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂ transport hTransport
    shift (coeff a) (coeff b) ρ₀ (Real.rpow_pos_of_pos hp _) (hCoeffFloor a ha) (hCoeffFloor b hb)
  let α := fun v : ℝ => 1 + radius * (v + 1 / 2)
  let event : Set ((nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
      (originalCutoffBody atlas chart i₁)) a => nativeSamplingUnitBall a) (R₁.packet.sheet j) (R₁.packet.arity j)) ×
    (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
      (originalCutoffBody atlas chart i₂)) a => nativeSamplingUnitBall a) (R₂.packet.sheet k) (R₂.packet.arity k))) :=
    {u |
      let u₁ := nativeRadialSourceSplit _ (A.take u.1).val
      let u₂ := nativeRadialSourceSplit _ (B₂.take u.2).val
      |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape idx.2.2.2) raw₁.2.1 (rows idx l))
        (shift + (α u₁.2 * coeff a) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u₁.1 +
          (α u₂.2 * coeff b) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u₂.1))).det| ≤
        (conversion * gain) * ρ₀ ^ n * h ^ par.η}
  have proj := material_radial_moment_pair_price R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k event
  have hPowEq : (conversion * gain) * ρ₀ ^ n * h ^ par.η = (conversion * gain) * h ^ par.detLoss := by
    dsimp only [ρ₀, PhysicalFeedbackParameters.detLoss]
    rw [← Real.rpow_mul_natCast hp.le, mul_assoc, ← Real.rpow_add hp]
    congr 2 <;> ring
  let key₁ := R₁.packet.key j ∘ angle₁
  let key₂ := R₂.packet.key k ∘ angle₂
  have sameVec (x : radialMomentBody arity₁ × radialMomentBody arity₂) :
      shift + coeff a • f₁ x.1 + coeff b • f₂ x.2 =
      let u₁ := nativeRadialSourceSplit _ (A.take (key₁ x.1)).val
      let u₂ := nativeRadialSourceSplit _ (B₂.take (key₂ x.2)).val
      shift + (α u₁.2 * coeff a) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u₁.1 +
        (α u₂.2 * coeff b) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u₂.1) :=
    vec_shift_smul_comm_mp shift
      (A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius (nativeRadialSourceSplit _ (A.take (key₁ x.1)).val).1)
      (transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius (nativeRadialSourceSplit _ (B₂.take (key₂ x.2)).val).1))
      (coeff a) (coeff b)
      (α (nativeRadialSourceSplit _ (A.take (key₁ x.1)).val).2)
      (α (nativeRadialSourceSplit _ (B₂.take (key₂ x.2)).val).2)
  have sameEv : {x : radialMomentBody arity₁ × radialMomentBody arity₂ |
      |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape idx.2.2.2) raw₁.2.1 (rows idx l))
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ (conversion * gain) * h ^ par.detLoss} =
      Prod.map key₁ key₂ ⁻¹' event := by
    ext x
    exact eq_iff_iff.mp (congrArg₂
      (fun v t => |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape idx.2.2.2) raw₁.2.1 (rows idx l)) v).det| ≤ t)
      (sameVec x) hPowEq.symm)
  have original : ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
      {x | |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape idx.2.2.2) raw₁.2.1 (rows idx l))
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ (conversion * gain) * h ^ par.detLoss} ≤
      ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
        (fee * h ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β)) := by
    have h1 := congrArg (((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real) sameEv
    have h2 := mul_le_mul_of_nonneg_left paidPair
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    exact h1.le.trans (proj.trans h2)
  let stem : A.live.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(A.live.mark, A.live.action), A.live.inCore, A.live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁ - (A.live.nominalJetPair (twoPartitionHalfRadius cbk rp)).1‖ ≤ r / 2 := by
    have close := (A.reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    exact clm_norm_sub_le_of_dist_le bound
  have changeFrame := comparison idx stem A.live.selected (R₁.normal.row z₁) nearRow
    (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) : IsFiniteMeasure (radialMomentHaar a₀) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi fun i =>
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (a₀ i)))).1
  letI : IsFiniteMeasure (radialMomentHaar arity₁) := finite arity₁
  letI : IsFiniteMeasure (radialMomentHaar arity₂) := finite arity₂
  apply le_trans _ original
  apply measureReal_mono
  intro draw bad
  let ξ := shift + coeff a • f₁ draw.1 + coeff b • f₂ draw.2
  change |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| ≤ gain * h ^ par.detLoss at bad
  calc
    _ ≤ cost idx * |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| := changeFrame ξ
    _ ≤ conversion * (gain * h ^ par.detLoss) := mul_le_mul (each idx) bad (abs_nonneg _) nn
    _ = _ := (mul_assoc _ _ _).symm

/-- Pairwise mixed-test pricing for arbitrary letter type `Letter` (namespace-local replica of
`OriginalTerminalTemplates.Anchors.charged_mixed_test_price`). -/
theorem twoPartition_charged_mixed_test_price
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > (0 : ℝ),
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀ ^ (par.η / 2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a, OriginalSpatialSiteRoom (h := qFrame) site (own a) j₀ met
        (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => (volume : Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => nativeSamplingUnitBall k))
        ((r / 2) * h₀ ^ par.β) (anchor a))
      (trace : ∀ a, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R a) true)
      (sheet : ∀ a, Fin (R a).packet.count) (arity : ∀ a, Fin (R a).packet.count → ℕ)
      (shape : ∀ a, (R a).packet.arity = fun j => arity a j + 1) (fine : Letter → Bool)
      (centers : Letter → E n) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a => (R a).packet.window) halo
      let ref := fun a k => (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
      let chartRead := fun a k => if a = k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k => if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) => chartRead a k
          (twoPartitionMomentFrequency ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) (arity k) (shape k) t)
        else fun _ => 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg, letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let wave := fun t : Bool => if t then h₀ ^ (blockExponent stage + 2 * par.β) else h₀ ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := twoPartitionActualKernelCoords (R a).packet (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ (E n),
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift + coeff a • freq a a t.1 + coeff b • freq a b t.2)).det| ≤ gain * h₀ ^ par.detLoss} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal *
                (radialOtherSheetMass (arity b) (sheet b)).toReal) *
                (fee * h₀ ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  have hpurch :=
    twoPartition_registered_material_moment_word_cost rp bank dual basis windows smoothShape spatial
  apply Exists.elim hpurch; intro ε₀ hp1
  apply Exists.elim hp1.2; intro order hp2
  apply Exists.elim hp2; intro dimension hp3
  have hp4 := hp3.2.2
  refine ⟨ε₀, hp1.1, order, dimension, hp3.1, hp3.2.1, ?_⟩
  intro exponent
  refine ⟨hp4.1, ?_⟩
  intro inverseBound gain hbound hg
  apply Exists.elim (hp4.2 inverseBound gain (zero_le_one.trans hbound) hg); intro fee hpay
  have costPos := hpay.1
  have paid := hpay.2
  refine ⟨fee, costPos, ?_⟩
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape fine
    centers halo coord zone ref idv chartRead freq sg letters tested word wave coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a, ha, b, hb, distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a, ha, b, hb, distinct, va, ?_⟩
  intro frame
  refine ⟨?_, ?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq, whereRead, ↓reduceIte] using
        (chartRead a k).continuous.measurable.comp
          (twoPartitionMomentFrequency_measurable
            ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq, whereRead, ↓reduceIte] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) => (0 : StrongDual ℝ (E n))))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      simp only [distinct, ↓reduceIte]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := StrongDual ℝ (E n))).trans hbound
    have raw := paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
      (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
      word fine (twoPartition_four_occurrences_mass sg letters) a ha b hb distinct frame shift
    simpa only [freq, if_pos va, if_pos vb, chartRead, if_pos rfl, idv, ContinuousLinearEquiv.refl_apply,
      twoPartitionMomentFrequency, map_smul] using raw

/-- Half-`β` sampling-radius (`(r / 2) * h ^ (par.β / 2)`) companion to
`twoPartition_registered_material_moment_word_cost`, keeping the exact two-band determinant
threshold `gain * h ^ par.detLoss` and the same (or tighter) LLL pair cost. -/
theorem twoPartition_registered_material_moment_word_cost_halfRadius
    {n : ℕ} {M : Type u} {L : Type v} {S : Type} {F : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n) :
    let Idx := Σ i : L, Σ side : Bool, Σ room : cbk.rooms i side, (cbk.template i side room).centers
    let templ := fun u : Idx => cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧
      ∀ inverseBound gain : ℝ, 0 ≤ inverseBound → 0 ≤ gain → ∃ fee > (0 : ℝ),
      ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h : ℝ,
        0 < h → h ≤ 1 → h ^ (par.η / 2) < ε₀ →
      let radius := (r / 2) * h ^ (par.β / 2)
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i₁ i₂ : L} {xm₁ xm₂ : M}
        (R₁ : OriginalSpatialSiteRoom (h := qFrame) site i₁ j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
            (originalCutoffBody atlas chart i₁)) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
            (originalCutoffBody atlas chart i₁)) k => nativeSamplingUnitBall k)) radius xm₁)
        (R₂ : OriginalSpatialSiteRoom (h := qFrame) site i₂ j₀ met
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
            (originalCutoffBody atlas chart i₂)) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
            weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
            (originalCutoffBody atlas chart i₂)) k => nativeSamplingUnitBall k)) radius xm₂)
        (tr₁ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₁ true)
        (tr₂ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₂ true)
        (j : Fin R₁.packet.count) (k : Fin R₂.packet.count),
      let A := tr₁.registered_sheet (anchors := bank) j
      let B₂ := tr₂.registered_sheet (anchors := bank) k
      ∀ z₁ ∈ R₁.packet.window, ∀ z₂ ∈ R₂.packet.window,
      ∀ (transport : StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)),
        ‖transport.symm.toContinuousLinearMap‖ ≤ inverseBound →
      ∀ (arity₁ : Fin R₁.packet.count → ℕ) (arity₂ : Fin R₂.packet.count → ℕ)
        (shape₁ : R₁.packet.arity = fun j => arity₁ j + 1)
        (shape₂ : R₂.packet.arity = fun j => arity₂ j + 1),
      ∀ {Letter : Type*} [DecidableEq Letter] (word : Letter →₀ ℤ) (fine : Letter → Bool),
        (∑ l ∈ word.support, |(word l : ℝ)|) ≤ 4 → ∀ a ∈ word.support, ∀ b ∈ word.support, a ≠ b →
        let wave := fun t : Bool => if t then h ^ (blockExponent stage + 2 * par.β) else h ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        let raw₁ := frozen_mean_jet R₁.normal (A.frozen.mark, A.frozen.action) z₁
        let raw₂ := frozen_mean_jet R₂.normal (B₂.frozen.mark, B₂.frozen.action) z₂
        let angle₁ := radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂ := radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁ := fun θ : radialMomentBody arity₁ =>
          let u := nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u.1
        let f₂ := fun θ : radialMomentBody arity₂ =>
          let u := nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1 + radius * (u.2 + 1 / 2)) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ (E n),
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ gain * h ^ par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
              (fee * h ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  intro Idx templ
  have hcost :=
    OriginalTerminalTemplates.registered_room_pair_cost
      (book := twoPartitionHalfRadius cbk rp) (anchors := bank)
      (fun i side room => (cbk.template i side room).quadraticWindows_smaller (windows i side room)
        (r / 2) (half_pos rp) (half_le_self rp.le))
      (fun _ _ _ => inferInstance) (fun _ _ _ => nativeSamplingUnitBall_compact _)
      (half_pos rp) spatial
  apply Exists.elim hcost; intro ε₀ hcost1
  have openThreshold := hcost1.1
  apply Exists.elim hcost1.2; intro order hcost2
  apply Exists.elim hcost2; intro dimension hcost3
  have po := hcost3.1
  have pd := hcost3.2.1
  have hcost4 := hcost3.2.2
  have positive := hcost4.1
  apply Exists.elim hcost4.2; intro registeredDual hcost5
  apply Exists.elim hcost5; intro rows charged
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁ - outputOrbitShape (u.2.2.1.val.shape (fun p =>
            nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
              B spray parameter (fun a x => (fields.2.1 a x).2) (chart u.1) j₀ (Prod.fst p))) w‖ ≤ r / 2 →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l => rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee * |(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee, hfee, works⟩ := twoPartition_registered_material_center_price (templ u)
        (windows _ _ _) u.2.2.2 full (by
          apply continuous_snd.continuousOn.clm_comp
          apply (u.2.2.1.val.continuousCarrier.clm_comp ((smoothShape u.1).mono u.2.2.1.val.subset)).comp
            continuous_fst.continuousOn
          exact fun _ hz => hz.1) dual (registeredDual u) basis (rows u)
      exact ⟨fee, hfee, fun w hw B₁ close _ => works w hw B₁ close⟩
    · exact ⟨1, le_rfl, fun _ _ _ _ onto frame _ =>
        (full (twoPartition_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  have costNN (i : L) (s : Bool) (room : cbk.rooms i s) (c : (cbk.template i s room).centers) :
      0 ≤ cost ⟨i, s, room, c⟩ := zero_le_one.trans (one ⟨i, s, room, c⟩)
  have hRoom (i : L) (s : Bool) (room : cbk.rooms i s) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ c : (cbk.template i s room).centers, cost ⟨i, s, room, c⟩ ≤ B :=
    exists_finset_upper_mp ((cbk.template i s room).centers)
      (fun c => cost ⟨i, s, room, c⟩) (costNN i s room)
  choose B_room hB_room_nn hB_room using hRoom
  have hSide (i : L) (s : Bool) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ room : cbk.rooms i s, B_room i s room ≤ B :=
    exists_finset_upper_mp (cbk.rooms i s) (B_room i s) (hB_room_nn i s)
  choose B_side hB_side_nn hB_side using hSide
  let B_chart (i : L) : ℝ := max (B_side i false) (B_side i true)
  have hB_chart_nn (i : L) : 0 ≤ B_chart i := le_trans (hB_side_nn i false) (le_max_left _ _)
  let conversion : ℝ := 1 + ∑ i : L, B_chart i
  have nn : 0 ≤ conversion :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hB_chart_nn i)
  have each (u : Idx) : cost u ≤ conversion := by
    rcases u with ⟨i, s, room, c⟩
    have h1 : cost ⟨i, s, room, c⟩ ≤ B_room i s room := hB_room i s room c
    have h2 : B_room i s room ≤ B_side i s := hB_side i s room
    have h3 : B_side i s ≤ B_chart i := by
      cases s
      · exact le_max_left _ _
      · exact le_max_right _ _
    have h4 : B_chart i ≤ ∑ j : L, B_chart j :=
      Finset.single_le_sum (fun j _ => hB_chart_nn j) (Finset.mem_univ i)
    exact (((h1.trans h2).trans h3).trans h4).trans (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1))
  refine ⟨ε₀, openThreshold, order, dimension, po, pd, ?_⟩
  intro exponent
  refine ⟨positive, ?_⟩
  intro inverseBound gain hi hg
  apply Exists.elim (charged inverseBound (conversion * gain) hi (mul_nonneg nn hg))
  intro fee hch
  have hfee := hch.1
  have paid := hch.2
  refine ⟨fee, hfee, ?_⟩
  intro stage par h hp hs thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ Letter decideLetter word fine _mass a ha b hb _distinct
    wave coeff raw₁ raw₂ angle₁ angle₂ f₁ f₂ frame shift
  let idx : Idx := ⟨i₁, true, A.live.room, A.live.center⟩
  let ρ₀ := h ^ (2 * par.β)
  have hCoeffFloor (l : Letter) (hl : l ∈ word.support) : ρ₀ ≤ |coeff l| := by
    have hml : (1 : ℝ) ≤ |(word l : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hl)
    dsimp only [coeff, wave, ρ₀]
    cases fine l
    · have hdiv : h ^ (blockExponent stage + 2 * par.β) / h ^ (blockExponent stage) = h ^ (2 * par.β) := by
        rw [← Real.rpow_sub hp]; congr 1; ring
      simp only [Bool.false_eq_true, ↓reduceIte, hdiv, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) hml
    · simp only [↓reduceIte, div_self (Real.rpow_pos_of_pos hp _).ne', mul_one]
      exact (Real.rpow_le_one hp.le hs (by linarith only [par.beta_pos])).trans hml
  have paidPair := paid stage (halfBetaFeedbackPar par) h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂
    transport hTransport shift (coeff a) (coeff b) ρ₀ (Real.rpow_pos_of_pos hp _) (hCoeffFloor a ha) (hCoeffFloor b hb)
  have hPaidMono : fee * h ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * (halfBetaFeedbackPar par).η -
      2 * (dimension : ℝ) * (halfBetaFeedbackPar par).β) ≤
      fee * h ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β) := by
    apply mul_le_mul_of_nonneg_left _ hfee.le
    apply Real.rpow_le_rpow_of_exponent_ge hp hs
    have hdimNN : (0 : ℝ) ≤ (dimension : ℝ) := Nat.cast_nonneg dimension
    change min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β ≤
      min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * (par.β / 2)
    nlinarith only [hdimNN, par.beta_pos]
  let α := fun v : ℝ => 1 + radius * (v + 1 / 2)
  let event : Set ((nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₁) j₀ g
      (originalCutoffBody atlas chart i₁)) a => nativeSamplingUnitBall a) (R₁.packet.sheet j) (R₁.packet.arity j)) ×
    (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart i₂) j₀ g
      (originalCutoffBody atlas chart i₂)) a => nativeSamplingUnitBall a) (R₂.packet.sheet k) (R₂.packet.arity k))) :=
    {u |
      let u₁ := nativeRadialSourceSplit _ (A.take u.1).val
      let u₂ := nativeRadialSourceSplit _ (B₂.take u.2).val
      |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape idx.2.2.2) raw₁.2.1 (rows idx l))
        (shift + (α u₁.2 * coeff a) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u₁.1 +
          (α u₂.2 * coeff b) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u₂.1))).det| ≤
        (conversion * gain) * ρ₀ ^ n * h ^ (halfBetaFeedbackPar par).η}
  have proj := material_radial_moment_pair_price R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k event
  have hPowEq : (conversion * gain) * ρ₀ ^ n * h ^ (halfBetaFeedbackPar par).η =
      (conversion * gain) * h ^ par.detLoss := by
    dsimp only [ρ₀, halfBetaFeedbackPar, PhysicalFeedbackParameters.detLoss]
    rw [← Real.rpow_mul_natCast hp.le, mul_assoc, ← Real.rpow_add hp]
    congr 2 <;> ring
  let key₁ := R₁.packet.key j ∘ angle₁
  let key₂ := R₂.packet.key k ∘ angle₂
  have sameVec (x : radialMomentBody arity₁ × radialMomentBody arity₂) :
      shift + coeff a • f₁ x.1 + coeff b • f₂ x.2 =
      let u₁ := nativeRadialSourceSplit _ (A.take (key₁ x.1)).val
      let u₂ := nativeRadialSourceSplit _ (B₂.take (key₂ x.2)).val
      shift + (α u₁.2 * coeff a) • A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius u₁.1 +
        (α u₂.2 * coeff b) • transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius u₂.1) :=
    vec_shift_smul_comm_mp shift
      (A.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₁ radius (nativeRadialSourceSplit _ (A.take (key₁ x.1)).val).1)
      (transport (B₂.live.directionAt (book := twoPartitionHalfRadius cbk rp) raw₂ radius (nativeRadialSourceSplit _ (B₂.take (key₂ x.2)).val).1))
      (coeff a) (coeff b)
      (α (nativeRadialSourceSplit _ (A.take (key₁ x.1)).val).2)
      (α (nativeRadialSourceSplit _ (B₂.take (key₂ x.2)).val).2)
  have sameEv : {x : radialMomentBody arity₁ × radialMomentBody arity₂ |
      |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape idx.2.2.2) raw₁.2.1 (rows idx l))
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ (conversion * gain) * h ^ par.detLoss} =
      Prod.map key₁ key₂ ⁻¹' event := by
    ext x
    exact eq_iff_iff.mp (congrArg₂
      (fun v t => |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape idx.2.2.2) raw₁.2.1 (rows idx l)) v).det| ≤ t)
      (sameVec x) hPowEq.symm)
  have original : ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
      {x | |(nativeRegisteredPencilMatrix j₀ (registeredDual idx)
        (fun l => rankQKernelGraph ((templ idx).nominatedShape idx.2.2.2) raw₁.2.1 (rows idx l))
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ (conversion * gain) * h ^ par.detLoss} ≤
      ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
        (fee * h ^ (min (1 / (2 * (order : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dimension : ℝ) * par.β)) := by
    have h1 := congrArg (((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real) sameEv
    have h2 := mul_le_mul_of_nonneg_left (paidPair.trans hPaidMono)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    exact h1.le.trans (proj.trans h2)
  let stem : A.live.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(A.live.mark, A.live.action), A.live.inCore, A.live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁ - (A.live.nominalJetPair (twoPartitionHalfRadius cbk rp)).1‖ ≤ r / 2 := by
    have close := (A.reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    exact clm_norm_sub_le_of_dist_le bound
  have changeFrame := comparison idx stem A.live.selected (R₁.normal.row z₁) nearRow
    (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) : IsFiniteMeasure (radialMomentHaar a₀) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi fun i =>
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (a₀ i)))).1
  letI : IsFiniteMeasure (radialMomentHaar arity₁) := finite arity₁
  letI : IsFiniteMeasure (radialMomentHaar arity₂) := finite arity₂
  apply le_trans _ original
  apply measureReal_mono
  intro draw bad
  let ξ := shift + coeff a • f₁ draw.1 + coeff b • f₂ draw.2
  change |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| ≤ gain * h ^ par.detLoss at bad
  calc
    _ ≤ cost idx * |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| := changeFrame ξ
    _ ≤ conversion * (gain * h ^ par.detLoss) := mul_le_mul (each idx) bad (abs_nonneg _) nn
    _ = _ := (mul_assoc _ _ _).symm

/-- Half-`β` sampling-radius (`(r / 2) * h₀ ^ (par.β / 2)`) companion to
`twoPartition_charged_mixed_test_price`. -/
theorem twoPartition_charged_mixed_test_price_halfRadius
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Basis (Fin n) ℝ (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > (0 : ℝ),
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀ ^ (par.η / 2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a, OriginalSpatialSiteRoom (h := qFrame) site (own a) j₀ met
        (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => (volume : Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z m ρ sf θ d ds ε δ C code
          weight (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own a)) j₀ g
          (originalCutoffBody atlas chart (own a))) k => nativeSamplingUnitBall k))
        ((r / 2) * h₀ ^ (par.β / 2)) (anchor a))
      (trace : ∀ a, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R a) true)
      (sheet : ∀ a, Fin (R a).packet.count) (arity : ∀ a, Fin (R a).packet.count → ℕ)
      (shape : ∀ a, (R a).packet.arity = fun j => arity a j + 1) (fine : Letter → Bool)
      (centers : Letter → E n) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a => (R a).packet.window) halo
      let ref := fun a k => (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
      let chartRead := fun a k => if a = k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k => if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) => chartRead a k
          (twoPartitionMomentFrequency ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) (arity k) (shape k) t)
        else fun _ => 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg, letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let wave := fun t : Bool => if t then h₀ ^ (blockExponent stage + 2 * par.β) else h₀ ^ (blockExponent stage)
        let coeff := fun l => (word l : ℝ) * (wave true / wave (fine l))
        ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := twoPartitionActualKernelCoords (R a).packet (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ (E n),
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift + coeff a • freq a a t.1 + coeff b • freq a b t.2)).det| ≤ gain * h₀ ^ par.detLoss} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal *
                (radialOtherSheetMass (arity b) (sheet b)).toReal) *
                (fee * h₀ ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  have hcost :=
    twoPartition_registered_material_moment_word_cost_halfRadius rp bank dual basis windows smoothShape spatial
  apply Exists.elim hcost; intro ε₀ hp1
  apply Exists.elim hp1.2; intro order hp2
  apply Exists.elim hp2; intro dimension hp3
  have hp4 := hp3.2.2
  refine ⟨ε₀, hp1.1, order, dimension, hp3.1, hp3.2.1, ?_⟩
  intro exponent
  refine ⟨hp4.1, ?_⟩
  intro inverseBound gain hbound hg
  apply Exists.elim (hp4.2 inverseBound gain (zero_le_one.trans hbound) hg); intro fee hpay
  have costPos := hpay.1
  have paid := hpay.2
  refine ⟨fee, costPos, ?_⟩
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape fine
    centers halo coord zone ref idv chartRead freq sg letters tested word wave coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a, ha, b, hb, distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a, ha, b, hb, distinct, va, ?_⟩
  intro frame
  refine ⟨?_, ?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq, whereRead, ↓reduceIte] using
        (chartRead a k).continuous.measurable.comp
          (twoPartitionMomentFrequency_measurable
            ((trace k).registered_sheet (anchors := bank) (sheet k))
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq, whereRead, ↓reduceIte] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) => (0 : StrongDual ℝ (E n))))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      simp only [distinct, ↓reduceIte]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := StrongDual ℝ (E n))).trans hbound
    have raw := paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
      (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
      word fine (twoPartition_four_occurrences_mass sg letters) a ha b hb distinct frame shift
    simpa only [freq, if_pos va, if_pos vb, chartRead, if_pos rfl, idv, ContinuousLinearEquiv.refl_apply,
      twoPartitionMomentFrequency, map_smul] using raw

end MaterialCenterPricing


end CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
