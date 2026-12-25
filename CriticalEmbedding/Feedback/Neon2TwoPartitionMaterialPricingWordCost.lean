import CriticalEmbedding.Feedback.Neon2TwoPartitionSingleCellConvert
import CriticalEmbedding.Feedback.Neon2TwoPartitionTemplateData
import CriticalEmbedding.Feedback.Neon2TwoPartitionWordCostCore

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option profiler true
set_option profiler.threshold 500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal InnerProductSpace TensorProduct Bundle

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
open CriticalEmbedding.Coefficients (RetainedSite)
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

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

open GlobalEmbedding.Paper.SymmetricSquareNorms

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  have : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance
attribute [local instance] _root_.CriticalEmbedding.NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

private local instance nativeRadialLaw_volume_haar (k : ℕ) :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _

private theorem clm_norm_sub_le_of_dist_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : _root_.Dist.dist x y ≤ a) :
    ‖x - y‖ ≤ a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact hd.symm ▸ hxy

universe u v

private theorem rankQKernelGraph_val_eq_wc {S E' : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {A₁ A₂ B₁ B₂ : S →L[ℝ] E'}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    {x₁ : A₁.ker} {x₂ : A₂.ker} (hx : (x₁ : S) = (x₂ : S)) :
    rankQKernelGraph A₁ B₁ x₁ = rankQKernelGraph A₂ B₂ x₂ := by
  subst hA; subst hB; congr 1; exact Subtype.ext hx

private theorem twoPartition_convert_single_cell_sub
    {n m h N : ℕ} {M : Type u} {A : Type*} {S : Type} {F : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → CriticalEmbedding.E N} {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N - n))}
    {B : Set A} {mat : A → M}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (E n)}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (m + 1) × CriticalEmbedding.E N)}
    {angular : A → E n →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (m + 1) × CriticalEmbedding.E N)}
    {σ : A → S} {sg : A → ℝ} {r r' : ℝ}
    {laws : B → ∀ d, Measure (NativeMarkSource 96 d)} {bodies : B → ∀ d, Set (NativeMarkSource 96 d)}
    {room : ReferenceOutputRoom f B mat names}
    {T : ReferenceOutputRoom.SamplingTemplate room j₀ met eb packet angular σ sg laws bodies r}
    {TH : ReferenceOutputRoom.SamplingTemplate room j₀ met eb packet angular σ sg laws bodies r'}
    {hr' : 0 < r'} {hle : r' ≤ r} (hT : TH = T.smaller r' hr' hle)
    (win : T.QuadraticWindows) (smoothShape : ContinuousOn packet B)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ F)
    (c : TH.centers) (regDual : Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    {K : Submodule ℝ S} (rowBasis : Basis (Fin n) ℝ K)
    (hK : K = (TH.nominatedShape c).ker)
    (rowFn : (S →L[ℝ] CriticalEmbedding.E h) → Fin n → S)
    (hrow : ∀ B₁ l, rowFn B₁ l =
      rankQKernelGraph (TH.nominatedShape c) B₁ ⟨(rowBasis l : S), hK ▸ (rowBasis l).2⟩) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ TH.window c,
      ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E h),
        ‖B₁ - outputOrbitShape (room.shape packet) w‖ ≤ r / 2 →
        Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
        |(nativeRegisteredPencilMatrix j₀ regDual (rowFn B₁) ξ).det| ≤
          fee * |(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
  subst hK
  have hfn : rowFn = fun B₁ l => rankQKernelGraph (TH.nominatedShape c) B₁ (rowBasis l) := by
    funext B₁ l; exact hrow B₁ l
  subst hfn
  exact twoPartition_convert_single_cell_of_eq hT win smoothShape dual basis c regDual rowBasis

private theorem rankQKernelGraph_B_eq_wc {n : ℕ} {S E' : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (A : S →L[ℝ] E') (v : Fin n → A.ker)
    {B₁ B₂ : S →L[ℝ] E'} (hB : B₁ = B₂) :
    (fun l => rankQKernelGraph A B₁ (v l)) = (fun l => rankQKernelGraph A B₂ (v l)) := by
  subst hB; rfl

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
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.OriginalRadialRoomTrace.registered_sheet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.OriginalTerminalTemplates.Address.directionAt
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRegisteredPencilMatrix
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRadialSourceSplit
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.radialMomentCommonRead
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.radialOtherSheetMass
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRadialBodies
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.nativeRadialLaws
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.materialSheetKey
  CriticalEmbedding.Endpoint.compactMaterialHaar
  CriticalEmbedding.Convergence.materialGridCenterMatrix
  GlobalEmbedding.Upgrade.rankQKernelGraph

private theorem abs_det_le_of_pencil_eq_wc {n : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {dual₁ dual₂ : Basis (Fin n) ℝ (StrongDual ℝ (E n))}
    {rows₁ rows₂ : Fin n → S} {v₁ v₂ : StrongDual ℝ (E n)} {t₁ t₂ : ℝ}
    (hd : dual₁ = dual₂) (hrows : rows₁ = rows₂) (hv : v₁ = v₂) (ht : t₁ = t₂)
    (hle : |(nativeRegisteredPencilMatrix j₀ dual₁ rows₁ v₁).det| ≤ t₁) :
    |(nativeRegisteredPencilMatrix j₀ dual₂ rows₂ v₂).det| ≤ t₂ := by
  subst hd; subst hrows; subst hv; subst ht; exact hle

section MaterialCenterPricing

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
      (nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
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
  -- Purchase the registered pencil once, and use precisely its chosen
  -- dual bank and row bases in the determinant conversion.
  have hcost :=
    twoPartition_word_cost_registered_pencil
      (n := n) (M := M) (L := L) (Vg := S)
      (pos := pos) («D» := inv) (Nmin := Nmin) (raw := raw) (z := z) (m := m)
      (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ)
      (C := C) (code := code) (f := f) (g := g) (weight := weight) (weak := weak)
      (fields := fields) (B := B) (spray := spray) (q := parameter)
      (atlas := atlas) (qFrame := qFrame) (names := names)
      (j₀ := j₀) (basis₀ := basis₀) (met := met) (eb := eb) (chart := chart)
      (r := r / 2) (δ₁ := δ₁) (δpos := δpos) (δsmall := δhalf)
      (cbk := twoPartitionHalfRadius cbk rp) bank
      (fun i side room => (cbk.template i side room).quadraticWindows_smaller
        (windows i side room) (r / 2) (half_pos rp) (half_le_self rp.le))
      (half_pos rp) spatial
  apply Exists.elim hcost; intro ε₀ hcost1
  apply Exists.elim hcost1.2; intro order hcost2
  apply Exists.elim hcost2; intro dimension hcost3
  have hcost4 := hcost3.2.2
  apply Exists.elim hcost4.2; intro registeredDual hcost5
  apply Exists.elim hcost5; intro rows charged
  have hcell (i : L) (side : Bool)
      (room : (twoPartitionHalfRadius cbk rp).rooms i side)
      (c : ((twoPartitionHalfRadius cbk rp).template i side room).centers) :=
    twoPartition_convert_single_cell_sub
      (n := n) (m := inv.beforePulse) (h := qFrame) (N := 2 * n - 1)
      (M := M) (S := S) (F := F) (f := f) (names := names)
      (j₀ := j₀) (met := met) (eb := eb) (r := r) (r' := r / 2)
      (T := cbk.template i side room)
      (TH := (twoPartitionHalfRadius cbk rp).template i side room)
      (hr' := half_pos rp) (hle := half_le_self rp.le) rfl
      (windows i side room) (smoothShape i) dual basis c
      (registeredDual ⟨i, side, room, c⟩) (rows ⟨i, side, room, c⟩)
      (by ext v; rfl)
      (fun B₁ l => rankQKernelGraph _ B₁ (rows ⟨i, side, room, c⟩ l))
      (fun B₁ l => rankQKernelGraph_val_eq_wc rfl rfl rfl)
  have hconversion := twoPartition_nested_finset_bound
    (twoPartitionHalfRadius cbk rp).rooms
    (fun i side room => ((twoPartitionHalfRadius cbk rp).template i side room).centers)
    (fun _ _ _ _ _ _ hxy hP w hw B₁ hclose onto frame ξ =>
      (hP w hw B₁ hclose onto frame ξ).trans (mul_le_mul_of_nonneg_right hxy (abs_nonneg _)))
    hcell
  apply Exists.elim hconversion; intro conversion hconv
  refine ⟨ε₀, hcost1.1, order, dimension, hcost3.1, hcost3.2.1, ?_⟩
  intro exponent
  refine ⟨hcost4.1, ?_⟩
  intro inverseBound gain hi hg
  apply Exists.elim (charged inverseBound (conversion * gain) hi
    (mul_nonneg hconv.1 hg)); intro fee hch
  refine ⟨fee, hch.1, ?_⟩
  have nn := hconv.1
  have comparison := hconv.2
  have paid := hch.2
  intro stage par h hp hs thin radius
  dsimp (config := { zeta := false }) only [radius]
  intro site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A
  dsimp (config := { zeta := false }) only [A]
  intro B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ Letter decideLetter word fine mass a ha b hb distinct
    wave coeff raw₁ raw₂ angle₁ angle₂ f₁ f₂ frame shift
  have originalRaw :=
    paid stage par h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂ transport hTransport
      arity₁ arity₂ shape₁ shape₂ word fine mass a ha b hb distinct shift
  let stem : (tr₁.registered_sheet (anchors := bank) j).live.room.val.core ×ˢ
      orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨((tr₁.registered_sheet (anchors := bank) j).live.mark,
      (tr₁.registered_sheet (anchors := bank) j).live.action),
      (tr₁.registered_sheet (anchors := bank) j).live.inCore,
      (tr₁.registered_sheet (anchors := bank) j).live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁ -
      ((tr₁.registered_sheet (anchors := bank) j).live.nominalJetPair (twoPartitionHalfRadius cbk rp)).1‖ ≤ r / 2 := by
    have close := ((tr₁.registered_sheet (anchors := bank) j).reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    exact clm_norm_sub_le_of_dist_le bound
  have changeFrame := comparison i₁ true
    (tr₁.registered_sheet (anchors := bank) j).live.room
    (tr₁.registered_sheet (anchors := bank) j).live.center stem
    (tr₁.registered_sheet (anchors := bank) j).live.selected
    (R₁.normal.row z₁) nearRow (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) :
      IsFiniteMeasure (radialMomentHaar a₀) := by
    let K := radialMomentBody a₀
    let laws := fun i : Fin num =>
      nativeRadialLaw (volume : Measure (NativeMarkSource 96 (a₀ i)))
    have (i : Fin num) := nativeMark_volume_haar (a₀ i)
    have (i : Fin num) : (laws i).IsAddHaarMeasure :=
      nativeRadialLaw_haar (k := a₀ i)
        (volume : Measure (NativeMarkSource 96 (a₀ i)))
    exact (compactMaterialHaar_spec K (Measure.pi laws)
      (radial_moment_body_geometry a₀).1).1
  have : IsFiniteMeasure (radialMomentHaar arity₁) := finite arity₁
  have : IsFiniteMeasure (radialMomentHaar arity₂) := finite arity₂
  have : IsFiniteMeasure ((radialMomentHaar arity₁).prod
      (radialMomentHaar arity₂)) := inferInstance
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans originalRaw
  intro draw bad
  let ξ := shift + coeff a • f₁ draw.1 + coeff b • f₂ draw.2
  have h1 := (changeFrame ξ).trans (mul_le_mul_of_nonneg_left bad nn)
  refine abs_det_le_of_pencil_eq_wc ?_ ?_ ?_ (mul_assoc conversion gain (h ^ par.detLoss)).symm h1
  · rfl
  · exact rankQKernelGraph_B_eq_wc _ _ rfl
  · dsimp only [ξ]

end MaterialCenterPricing

end CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
