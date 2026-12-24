import CriticalEmbedding.Coefficients.NativeMeasuredProjectionPrices

/-! Modular slice `NativeMeasuredForcingPlateaus` extracted from `NativeMeasuredSmoothedShape.lean`. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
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
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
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

private theorem clm_dist_le_of_norm_sub_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : ‖x - y‖ ≤ a) :
    _root_.Dist.dist x y ≤ a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact hd.le.trans hxy

private theorem clm_norm_sub_le_of_dist_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : _root_.Dist.dist x y ≤ a) :
    ‖x - y‖ ≤ a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact hd.symm ▸ hxy

private theorem clm_norm_le_of_dist_le_and_norm_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a b : ℝ} (hxy : _root_.Dist.dist x y ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x‖ ≤ a + b := by
  have h1 : ‖x - y‖ ≤ a := clm_norm_sub_le_of_dist_le hxy
  have hx : x = (x - y) + y := by
    apply ContinuousLinearMap.ext
    intro v
    exact (sub_add_cancel (x v) (y v)).symm
  calc ‖x‖ = ‖(x - y) + y‖ := congrArg (fun f : E →L[ℝ] F => ‖f‖) hx
       _ ≤ ‖x - y‖ + ‖y‖ := ContinuousLinearMap.opNorm_add_le (x - y) y
       _ ≤ a + b := add_le_add h1 hy

private theorem clm_norm_sub_triangle
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y z : E →L[ℝ] F} {a b : ℝ} (hxy : ‖x - y‖ ≤ a) (hyz : ‖y - z‖ ≤ b) :
    ‖x - z‖ ≤ a + b := by
  have hxz : x - z = (x - y) + (y - z) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (sub_add_sub_cancel (x v) (y v) (z v)).symm
  calc ‖x - z‖ = ‖(x - y) + (y - z)‖ := congrArg (fun f : E →L[ℝ] F => ‖f‖) hxz
       _ ≤ ‖x - y‖ + ‖y - z‖ := ContinuousLinearMap.opNorm_add_le (x - y) (y - z)
       _ ≤ a + b := add_le_add hxy hyz

private theorem window_point_preimage_ball_isOpen {n d N : ℕ} {Reg Lab Donor Copy : Type*}
    (w : Window Reg Lab Donor Copy n d N) (c : CriticalEmbedding.E n) (r : ℝ) :
    IsOpen (w.point ⁻¹' Metric.ball c r) := by
  have hcont : Continuous (fun y : CriticalEmbedding.E n => w.center + (w.scale : ℝ) • y) :=
    continuous_const.add (continuous_id.const_smul (w.scale : ℝ))
  exact Metric.isOpen_ball.preimage hcont

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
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
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A)
  A price η u)

variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
variable (doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n)
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) j).F
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (j + 1)).F)

variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse + 1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
variable (J : ℕ) (charge fund cap τ : ℝ)

private local instance normalComplete (x : M) : CompleteSpace (normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f x) :=
  FiniteDimensional.complete ℝ _

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
variable (blocks : PhysicalTransferBlocks atlas)

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb
local notation "Nrm" => normalSpace (I := IM) f
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] Amb)) → ℝ)
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "PhysicalSlow" => (M × Icc (materialPulseLower 4) (materialPulseUpper 4))
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i
local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "αt" => (A * rt)
local notation "bCount" => «D».beforePulse
local notation "ψ" => originalPaidCopyWeight core copies
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Local" => Window (Register n)
  (physicalTerminalLabels (Hdebit ε ratios rp rt strength)) (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "Rnormal" => Fin ((2 * n - 1) - n)
local notation "State" => PhysicalIterationState (n := n) (M := M)
local notation "pull" i:arg => ((atlas.chart i).symm : Model → M)
local notation "roomBase" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a / 8)
local notation "actualFrame" a:arg i:arg w:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇ place.smooth hh place.immersive place.door rooms names seeds width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors a (pull i) (w).point
local notation "Fout" =>
  terminalInstalledMap
    (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
      (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x)))
    (Hdebit ε ratios rp rt strength)
    (fun x => fundedTerminalWeakReader ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x)))
    (fun i x => fundedTerminalNamedAxis ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x)) i)
    (nativeFundedMaterials (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw rawSmooth ε ψ
      (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
                place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      (fun x => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
        (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
          width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x))
      (fun i : Fin (bCount + 1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
      (fundedHistoryStrength «D» χ strength (fun x =>
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x).val)))
    (historyMap (n := n) innerData
      (criticalHistoryColumns «D» h₇
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄))
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width
      (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) (bCount + 1))
    terminalWidth αt strength
local notation "funded" i:arg y:arg start:arg => jetWithNativeTangentLift
  (receiptCarriedWindow
    (terminalFourierChartData
      (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
                place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      (pull i))
    (terminalDebitChartData (Hdebit ε ratios rp rt strength) (pull i))
    (fun y₀ => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors ((pull i) y₀)))
    id id
    (fun j => (fun k : Fin (bCount + 1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) k) j ∘ (pull i))
    (fun j => fundedHistoryStrength «D» χ strength (fun x =>
      (incomingPulseMark innerData
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s)
        (realize (n := n) innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1)
        (realize_carries innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1)
          doors bCount)
        pulseWidth x).val) j ∘ (pull i))
    (historyMap (n := n) innerData
      (criticalHistoryColumns «D» h₇
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄))
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width
      (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) (bCount + 1) ∘ (pull i))
    (withRegisteredNativeInvoice (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw ε ψ
      (pull i) (alignNativeWindow ({start with t := τ, eOld := cap} : Local) y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))) (fun _ => fund) (fun _ => pulseWidth)))


section OriginalFrozenTarget

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  (tensor : Fibre≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

local notation "originalModel₀" e:arg i:arg a:arg center:arg =>
  originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=e) tensor i a center
local notation "originalFast₀" e:arg basis₀:arg c:arg a:arg center:arg y:arg =>
  originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (terminalWidth:=e) tensor basis₀ c a center y
local notation "smoothed₀" e:arg a:arg centers:arg start:arg small:arg stage:arg state:arg =>
  originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
    tensor blocks a centers start small stage state
local notation "shapeAt₀" e:arg a:arg centers:arg start:arg small:arg stage:arg state:arg radius:arg =>
  OriginalSmoothedShapeAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
    (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=e)
    tensor blocks a centers start small stage state radius


section OriginalReferenceSampling

open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise ENNReal

local notation "ObsHost" => HeldChartMark Model (n/20) × Fibre
local notation "ObsRaw" => (CriticalEmbedding.E («D».beforePulse+1) × Amb)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "unitShell" b₀:arg c:arg k:arg =>
  nominalUnitChartCore (f:=f) b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) c tensor g k
local notation "nominalShape" b₀:arg c:arg =>
  nominalPacketShape b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor
local notation "nominalJet" b₀:arg c:arg =>
  nominalPacketDerivative b₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B spray q
    (fun h x => (fields.2.1 h x).2) c tensor

local notation "angleMark" e:arg x:arg => centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
local notation "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*Recipe.pulsePhase innerData x
local notation "terminalMark" c:arg e:arg x:arg => ((extChartAt IM c) x,angleMark e x,nominalPulseRepresentative (realPhase x))
local notation "actualAngularKernel" e:arg x:arg =>
  materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (materialRawDecode q)
    (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,
      incomingPulseMark innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s)
        (realize (n:=n) innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
        (realize_carries innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1) doors bCount) pulseWidth x)

local notation "materialBody" chart:arg i:arg => originalCutoffBody atlas chart i
local notation "roomShell" basis₀:arg chart:arg i:arg => unitShell basis₀ (chart i) (materialBody chart i)
local notation "outputRoom" basis₀:arg chart:arg i:arg =>
  ReferenceOutputRoom f (roomShell basis₀ chart i) (fun w : ObsHost => (extChartAt IM (chart i)).symm w.1.1) names

local notation "trueNodes" b₀:arg metric₀:arg coordinates:arg chart₀:arg sourceLaw:arg supp₀:arg r₀:arg i₀:arg x₀:arg hx₀:arg row₀:arg jet₀:arg =>
  OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas)
    (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray) tensor b₀ metric₀ coordinates chart₀
    sourceLaw supp₀ r₀ i₀ x₀ hx₀ row₀ jet₀


section MeasuredNormalMean

open _root_.CriticalEmbedding.Endpoint

include hh rawSmooth in
/-- On the same native chart and the same corrected state, both parts of the
row jet have a single spatial price fixed before the state. A subsequently
specified physical length must fit the actual chart collar and pay the
displayed cost at the state's smoothing width. -/
theorem reached_spatial_row_pair_at_length (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (J : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
    let m₁ := max 1 J+1
    let P := max L 1
    ∃ Cproj>0,∃ Kfast>0,∃ Kvalue>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
      (stage:ℕ) (state:State) (low:ℝ)
      (analytic:PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state)
      (grade : max 1 J+2≤(blocks.block (stage+1)).grade),
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width*state.amplitude^(blocks.block stage).ε
      let σ := (terminalWidth:ℝ)*αt
      let Fn := installedPosition Fout state.position σ
      let Din := originalTransferDemand g Fn σ state.amplitude
      let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
        native.cutoff state.position Din
      let Fbar := installedPosition Fout pair.1 σ
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ (w₁:FiniteInstallationFamily.Scale),(w₁:ℝ)≤1 → (w₁:ℝ)≤β → ∀ (y:Model) (d₀:ℝ),0<d₀ → d₀≤(w₁:ℝ) →
      ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),Metric.closedBall y d₀⊆N.domain∩V →
      AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (K:ℝ),FullMetricRowJetPrice metric m₁ K (field y) →
      ∀ tol:ℝ,
      let old := (originalModel₀ terminalWidth i a (centers i)) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      let H := |αt⁻¹| * P
      let R := ∑ k:Fin qFrame, ‖materialRowInsertion tensor k‖*
        (2^m₁*(((qFrame:ℝ)*2)*Cproj)*H)
      let Rrow := (1+((m₁:ℝ)+1)*((tol+Kfast+R)*K))*R
      ∀ η:ℝ,0<η → ∀ t:FiniteInstallationFamily.Scale,(t:ℝ)≤d₀ → (t:ℝ)≤w₁ →
        (t:ℝ)*(1+Rrow/(w₁:ℝ))≤η*(w₁:ℝ) →
        let Rjoint := tol+max Kvalue Kfast+η
        (∀ x∈Metric.closedBall y (t:ℝ),‖N.row x-N.row y‖≤η ∧
          ‖fderiv ℝ N.row x-fderiv ℝ N.row y‖≤η) ∧
        WeightedJetBound J t (Metric.closedBall y (t:ℝ)) N.row Rjoint ∧
        WeightedJetBound J t (Metric.closedBall y (t:ℝ)) (fderiv ℝ N.row) Rjoint := by
  intro m₁ P
  obtain ⟨Cproj,cp,Kfast,kp,purchase⟩ := reached_normal_row_first_jet_from_state
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw (max 1 J) L α₀ hα
  obtain ⟨Kvalue,hval,measuredPair⟩ := original_complete_first_pair_price (width:=width)
    (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place) (seed:=seed)
    (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth) (U:=U) (tensor:=tensor)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
  refine ⟨Cproj,cp,Kfast,kp,Kvalue,hval,?_⟩
  intro a centers start small stage state low analytic grade i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field column w₁ unit fit y d₀ hd₀ dw N
    keep affine value deriv metric K early tol old fast «near» H R Rrow η hη t inside smaller fee Rjoint
  have center : y∈Metric.closedBall y d₀ := Metric.mem_closedBall_self hd₀.le
  have withinNative : Metric.closedBall y d₀⊆V∩e.target := fun x hx=>⟨(keep hx).2,N.inside (keep hx).1⟩
  have actualJet := purchase a centers start small stage state low analytic grade column w₁ unit fit
    (Metric.closedBall y d₀) y center withinNative (Metric.closedBall_subset_closedBall dw)
    N affine value deriv metric K early tol «near»
  have modelBound : ‖old‖≤Kvalue := (measuredPair terminalWidth a (centers i) y (keep center).2).1
  have valueCenter : ‖N.row y‖≤tol+max Kvalue Kfast := by
    rw [value]
    exact clm_norm_le_of_dist_le_and_norm_le
      ((le_max_left _ (_root_.Dist.dist (fderiv ℝ field y) fast)).trans «near».le)
      (modelBound.trans (le_max_left _ _))
  have fastCenter : ‖fderiv ℝ N.row y‖≤tol+max Kvalue Kfast :=
    actualJet.1.trans (add_le_add le_rfl (le_max_right _ _))
  have smooth₀ (x:Model) (hx:x∈Metric.closedBall y d₀) : DifferentiableAt ℝ N.row x :=
    (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds (keep hx).1)).differentiableAt (by simp)
  have smooth₁ (x:Model) (hx:x∈Metric.closedBall y d₀) : DifferentiableAt ℝ (fderiv ℝ N.row) x :=
    ((N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)).contDiffAt
      (N.openDomain.mem_nhds (keep hx).1)).differentiableAt (by simp)
  exact spatial_row_pair_at_prescribed_scale N.row J w₁ t unit y d₀ hd₀ Rrow actualJet.2.1
    smooth₀ smooth₁ (tol+max Kvalue Kfast) η valueCenter fastCenter hη inside smaller fee

include hh rawSmooth in
/-- Shrink the original admissible material neighborhood at the same center, within any
previously specified signed/Haar buffer. The smoothed row stays close to its nominal value
and all positive weighted spatial derivatives have a common price. -/
theorem reached_normal_row_on_purchased_subball (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (d₁ : ℕ) (L α₀ : ℝ) (hα : 0<α₀) :
    let m₁ := max 1 d₁
    ∃ Kvalue>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
      (stage:ℕ) (state:State) (low:ℝ)
      (analytic:PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state)
      (grade : m₁+1≤(blocks.block (stage+1)).grade),
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width*state.amplitude^(blocks.block stage).ε
      let σ := (terminalWidth:ℝ)*αt
      let Fn := installedPosition Fout state.position σ
      let Din := originalTransferDemand g Fn σ state.amplitude
      let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
        native.cutoff state.position Din
      let Fbar := installedPosition Fout pair.1 σ
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ (y:Model),y∈V →
      ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),y∈N.domain → AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      ∀ (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (K:ℝ),FullMetricRowJetPrice metric m₁ K (field y) →
      ∀ tol:ℝ,
      let old := (originalModel₀ terminalWidth i a (centers i)) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (η d₀:ℝ),0<η → 0<d₀ →
      ∃ δloc>0,δloc≤d₀ ∧ δloc≤1 ∧ δloc≤β ∧
        Metric.closedBall y δloc⊆N.domain∩V ∧
        ∀ v:{r:ℝ // 0<r},(v:ℝ)≤δloc →
          (∀ z∈Metric.closedBall y (v:ℝ),‖N.row z-N.row y‖≤η ∧ ‖N.row z-old‖≤η+tol) ∧
          WeightedJetBound d₁ v (Metric.closedBall y (v:ℝ)) N.row (tol+Kvalue+η) := by
  intro m₁
  obtain ⟨Cproj,cp,Kfast,kp,purchase⟩ := reached_normal_row_with_original_fast_price
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
    (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw m₁ L α₀ hα
  obtain ⟨Kvalue,kval,measuredPair⟩ := original_complete_first_pair_price (width:=width)
    (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (U:=U) (tensor:=tensor) basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
  refine ⟨Kvalue,kval,?_⟩
  intro a centers start small stage state low analytic grade i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field columns y yV N yN affine value deriv
    metric K early tol old fast «near» η d₀ hη hd₀
  have βpos : 0<β := by
    dsimp only [β]
    have ampl := state.positive
    have size := state.width_pos
    positivity
  let w₁ : FiniteInstallationFamily.Scale := ⟨min 1 β,lt_min zero_lt_one βpos⟩
  have unit : (w₁:ℝ)≤1 := min_le_left _ _
  have fit : (w₁:ℝ)≤β := min_le_right _ _
  have opV : IsOpen V := window_point_preimage_ball_isOpen w₀ _ _
  obtain ⟨t,ht,ball⟩ := Metric.isOpen_iff.mp (N.openDomain.inter opV) y ⟨yN,yV⟩
  let rad₀ := min (t/2) (min d₀ (w₁:ℝ))
  have pos₀ : 0<rad₀ := lt_min (half_pos ht) (lt_min hd₀ w₁.property)
  have keep : Metric.closedBall y rad₀⊆N.domain∩V :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self ht))).trans ball
  have buffer : Metric.closedBall y rad₀⊆V∩e.target :=
    fun z hz=>⟨(keep hz).2,N.inside (keep hz).1⟩
  have dw : rad₀≤(w₁:ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  have grade' : max 1 m₁+1≤(blocks.block (stage+1)).grade := by
    rw [max_eq_right (show 1≤m₁ from le_max_left _ _)]
    exact grade
  have rowPrice := purchase a centers start small stage state low analytic grade' columns w₁ unit fit
    (Metric.closedBall y rad₀) y (Metric.mem_closedBall_self pos₀.le) buffer (Metric.closedBall_subset_closedBall dw)
    N affine value deriv metric K early tol «near»
  have diff (z:Model) (hz:z∈Metric.closedBall y rad₀) : DifferentiableAt ℝ N.row z :=
    (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds (keep hz).1)).differentiableAt (by simp)
  have first : ‖N.row y-old‖≤tol := by
    rw [value]
    exact clm_norm_sub_le_of_dist_le
      ((le_max_left _ (_root_.Dist.dist (fderiv ℝ field y) fast)).trans «near».le)
  have costVal : ‖old‖≤Kvalue := (measuredPair terminalWidth a (centers i) y yV).1
  have center : ‖N.row y‖≤tol+Kvalue := by
    rw [value]
    exact clm_norm_le_of_dist_le_and_norm_le
      ((le_max_left _ (_root_.Dist.dist (fderiv ℝ field y) fast)).trans «near».le) costVal
  have dd : rad₀≤d₀ := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨pos,serve⟩ := normal_row_price_on_refined_ball N.row y d₁ w₁ rad₀ pos₀ _ rowPrice
    diff (tol+Kvalue) η center hη
  refine ⟨_,pos,(min_le_left _ _).trans dd,
    (min_le_left _ _).trans (dw.trans unit),(min_le_left _ _).trans (dw.trans fit),
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans keep,?_⟩
  intro v hv
  obtain ⟨cost,all⟩ := serve v hv
  refine ⟨fun z hz=>⟨cost z hz,?_⟩,all⟩
  exact clm_norm_sub_triangle (cost z hz) first

open GlobalEmbedding.Offline CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets in
include hh in
/-- The spatial forcing uses the tensor from the admitted coupled pair. Its chart
comparison table carries the state amplitude on both sides. Cancelling that positive
factor leaves exactly the booked gain and one fixed linear stress reading. -/
theorem reached_normal_forcing_price_on_subball
    (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
    (stage:ℕ) (state:State) (L α₀ low:ℝ)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (analytic:PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state) :
    let i:=rooms.chart a
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
    let e:=native.chart i
    let β:=state.width*state.amplitude^(blocks.block stage).ε
    let σ:=(terminalWidth:ℝ)*αt
    let Fn:=installedPosition Fout state.position σ
    let Din:=originalTransferDemand g Fn σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
      native.cutoff state.position Din
    let Fbar:=installedPosition Fout pair.1 σ
    let w₀:=funded i (centers i) start
    let V:=w₀.point ⁻¹' roomBase a
    let source:=chartTensorField e pair.2.val
    let read:=integerFeedbackStressRead tensor
    let gain:=exitGainPrice (n:=n) (blocks.block stage) (blocks.block (stage+1)).grade low
    ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ) (y:Model),y∈N.domain → y∈V →
      N.forcing=ᶠ[𝓝 y] read ∘ source → ∀ d₀>0,∃ radius>0,radius≤d₀ ∧
      Metric.closedBall y radius⊆N.domain∩V ∧
      (∀ z∈Metric.closedBall y radius,N.forcing=ᶠ[𝓝 z] read ∘ source) ∧
      ∀ (v:FiniteInstallationFamily.Scale),(v:ℝ)≤β → ∀ J≤(blocks.block (stage+1)).grade,
        WeightedJetBound J v (Metric.closedBall y radius) source gain ∧
        WeightedJetBound J v (Metric.closedBall y radius) N.forcing (‖read‖*gain) := by
  intro i native e β σ Fn Din pair Fbar w₀ V source read gain N y atN atV forcing d₀ hd₀
  have opV : IsOpen V := window_point_preimage_ball_isOpen w₀ _ _
  have obs : V⊆atlas.observationSet centers terminalWidth i :=
    polar_native_room_observed (U:=U) rooms a centers terminalWidth
  obtain ⟨O,sub,opened,mem⟩ := mem_nhds_iff.mp
    (forcing.and ((N.openDomain.inter opV).mem_nhds ⟨atN,atV⟩))
  have inside : O⊆N.domain∩V := fun z hz => (sub hz).2
  have germ : EqOn N.forcing (read ∘ source) O := fun z hz => (sub hz).1
  obtain ⟨d,hd,ball⟩ := Metric.isOpen_iff.mp opened y mem
  let radius:=min d₀ (d/2)
  have positive : 0<radius := lt_min hd₀ (half_pos hd)
  have smallBall : Metric.closedBall y radius⊆O :=
    (Metric.closedBall_subset_ball ((min_le_right d₀ _).trans_lt (half_lt_self hd))).trans ball
  have hFn : ContMDiff IM 𝓘(ℝ,Target) ∞ Fn :=
    smoothFout.add (contMDiff_const_rescale state.position state.smooth σ)
  have input := incoming_tensor_total_contMDiff g Fn hFn state.positive.ne' Din
    (originalTransferDemand_spec g Fn σ state.amplitude state.positive)
  have output := (smoothedCorrectionPair_spec (blocks.block stage).grade β native.part native.chart
    native.maximal native.subordinate native.cutoff (fun j=>(native.regular j).1)
    (fun j=>(native.regular j).2.1) (fun j=>(native.regular j).2.2) state.position state.smooth Din input).2.2.2
  have smooth : ContDiffOn ℝ ∞ source e.target :=
    chartTensorField_contDiffOn e (native.maximal i) pair.2.val output
  have regular (z:Model) (hz:z∈O) : ContDiffAt ℝ ∞ source z :=
    smooth.contDiffAt (e.open_target.mem_nhds (N.inside (inside hz).1))
  have original (k:ℕ) (hk:k≤(blocks.block (stage+1)).grade) (z:Model) (hz:z∈O) :
      β^k*‖iteratedFDeriv ℝ k source z‖≤gain := by
    have raw := (analytic.native_tables small).2.2 i z (obs (inside hz).2)
    have paid := raw.2.2.2 k hk
    change β^k*‖iteratedFDeriv ℝ k (fun y=>chartComparisonDemand state.amplitude e pair.2 y) z‖≤
      state.amplitude*gain at paid
    rw [chartComparisonDemand_jet_norm state.amplitude state.positive.le pair.2 e z k
      ((regular z hz).of_le (by simp))] at paid
    change β^k*(state.amplitude*‖iteratedFDeriv ℝ k source z‖)≤state.amplitude*gain at paid
    by_contra! bad
    have strict := mul_lt_mul_of_pos_left bad state.positive
    rw [mul_left_comm state.amplitude (β^k) _] at strict
    exact (not_lt_of_ge paid) strict
  have hβ : 0≤β := (mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)).le
  have hG : 0≤gain :=
    (mul_nonneg (pow_nonneg hβ 0) (norm_nonneg _)).trans (original 0 (Nat.zero_le _) y mem)
  have eqNear (z:Model) (hz:z∈Metric.closedBall y radius) : N.forcing=ᶠ[𝓝 z] read ∘ source :=
    germ.eventuallyEq_of_mem (opened.mem_nhds (smallBall hz))
  refine ⟨radius,positive,min_le_left _ _,smallBall.trans inside,eqNear,?_⟩
  intro v fit J order
  have direct : WeightedJetBound J v (Metric.closedBall y radius) source gain := by
    refine ⟨hG,?_⟩
    intro k hk z hz
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le fit k) (norm_nonneg _)).trans
      (original k (hk.trans order) z (smallBall hz))
  refine ⟨direct,mul_nonneg (ContinuousLinearMap.opNorm_nonneg read) hG,?_⟩
  intro k hk z hz
  rw [((eqNear z hz).iteratedFDeriv ℝ k).eq_of_nhds]
  have act := read.norm_iteratedFDeriv_comp_left (regular z (smallBall hz)) (by simp : (k:ℕ∞ω)≤(∞ : ℕ∞ω))
  calc
    _ ≤ (v:ℝ)^k*(‖read‖*‖iteratedFDeriv ℝ k source z‖) :=
      mul_le_mul_of_nonneg_left act (pow_nonneg v.property.le _)
    _ = ‖read‖*((v:ℝ)^k*‖iteratedFDeriv ℝ k source z‖) := by ring
    _ ≤ ‖read‖*gain := mul_le_mul_of_nonneg_left (direct.2 k hk z hz) (ContinuousLinearMap.opNorm_nonneg read)

/-- Keep the same smooth material partition and its chart representatives. After the
partition is fixed, one positive upper scale makes all of its weighted jets cost at
most one. Every owning chart still evaluates the original partition function. -/
theorem finite_material_part_weight_scale {I:Type*} [Fintype I]
    (P:SmoothPartitionOfUnity I IM M (univ:Set M)) (es:I→OpenPartialHomeomorph M Model)
    (maximal:∀ i,es i∈IsManifold.maximalAtlas IM ∞ M) (c:I→Model) (r:I→ℝ) (A:I→Set Model)
    (sub:∀ i,tsupport (P i:M→ℝ)⊆(es i).source∩(es i) ⁻¹' Metric.ball (c i) (r i/2))
    (inside:∀ i,Metric.closedBall (c i) (r i)⊆(es i).target∩A i) (J:ℕ) :
    let part:=fun i=>materialChartPart (es i) (P i)
    ∃ δ>0,∀ (v:FiniteInstallationFamily.Scale),(v:ℝ)≤δ →
      ∀ i,WeightedJetBound J v (univ:Set Model) (part i) 1 ∧
        EqOn (part i) ((P i:M→ℝ) ∘ ((es i).symm:Model→M)) (es i).target := by
  intro part
  obtain ⟨each,_sum,book⟩ := finite_euclidean_material_partition P es maximal c r A sub inside
  obtain ⟨C,positive,price⟩ := book J
  let δ:=min 1 (1/C)
  refine ⟨δ,lt_min zero_lt_one (one_div_pos.mpr positive),?_⟩
  intro v fit i
  refine ⟨⟨zero_le_one,?_⟩,materialChartPart_on_target (es i) (P i)⟩
  intro k hk z hz
  cases k with
  | zero =>
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg ((each i).2.2.2.2.1 z).1]
    exact ((each i).2.2.2.2.1 z).2
  | succ l =>
    have small : (v:ℝ)≤1 := fit.trans (min_le_left _ _)
    have cost : (v:ℝ)*C≤1 := (le_div_iff₀ positive).1 (fit.trans (min_le_right _ _))
    have scale : (v:ℝ)^(l+1)≤(v:ℝ) := by
      simpa only [pow_one] using
        (pow_le_pow_of_le_one v.property.le small (Nat.succ_le_succ (Nat.zero_le l)))
    exact (mul_le_mul scale (price i (l+1) hk z) (norm_nonneg _) v.property.le).trans cost

include hh rawSmooth in
/-- Spend the original compact inverse and reader allowances around the center row,
using its exact physical material coordinate and the same output basis. -/
theorem original_mean_reader_at_reached_row (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (order:ℕ) (δ₁ K:ℝ)
    (bought:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i) qFrame metric order δ₁ K) :
    ∀ (trm:FiniteInstallationFamily.Scale) (a:M),let i:=rooms.chart a
      ∀ center y:Model,let point:=center+(trm:ℝ) • y
      point∈roomBase a → ∀ F:Fibre→L[ℝ]ObsOut,‖F-(originalModel₀ trm i a center) y‖≤δ₁ →
        FullMetricRowJetPrice metric order K F ∧ FullMeanReaderJetPrice metric order K F := by
  intro trm a i center y point inner F «near»
  have cut : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←charts i] using atlas.supportCutoff i
  have big : point∈Metric.closedBall (atlas.chart i a) (rooms.radius a) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [rooms.positive a]) inner)
  have member : point∈tsupport (atlas.cutoff i) :=
    subset_tsupport _ ((rooms.supported a _ big).2.1.trans_ne one_ne_zero)
  have hy:=cut member
  let x:=(extChartAt IM (chart i)).symm point
  have mx : x∈originalCutoffBody atlas chart i := ⟨point,member,rfl⟩
  have source:=originalCutoffBody_source atlas chart i cut
  let p:=((extChartAt IM (chart i)) x,angleMark trm x,realPhase x)
  let carrier:=completeObservationMap names (Nrm x) (seeds.basis a x)
  have zero : (originalModel₀ trm i a center) y=carrier.comp ((nominalShape basis₀ (chart i)) p) :=
    (original_polar_frozen_packet (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=trm)
      tensor basis₀ i (chart i) a (charts i) center y hy solve hs rangeχ marked imm rad geom rot hd hsf hds hw).1
  apply original_terminal_mean_reader_jets_at
    (b:=basis₀) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (σ:=χ) (strength:=strength) (weight:=weight) (rp:=pulseWidth)
    (Radii:=fun _ _=>1) (baseField:=B) (spray:=spray) (parameter:=q) (bounded:=fun h x=>(fields.2.1 h x).2)
    (c:=chart i) (j:=tensor) g (originalCutoffBody atlas chart i) source rawSmooth solve.2.1
    metric order δ₁ K (bought i) x mx (source mx) trm names (seeds.basis a x) F
  change ‖F-carrier.comp ((nominalShape basis₀ (chart i)) p)‖≤δ₁
  rwa [←zero]

open GlobalEmbedding.Offline in
include hh rawSmooth in
/-- Both pieces of the actual residual at the same chart and state, weighted once by
the placed partition function. All three source budgets apply on the same small ball. -/
theorem reached_partitioned_mean_forcing_price (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (d₁ : ℕ) (L α₀ : ℝ) (hα : 0<α₀)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (positive:∀ Q:Fibre,Q≠0→0<metric Q Q)
    (δ₁ K:ℝ) (bought:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i) qFrame metric (max 1 d₁) δ₁ K)
    (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) :
    let m₁ := max 1 d₁
    ∃ Kvalue>0,∀ (a:M) (centers:«ι»→Model) (start:Local) (small:(terminalWidth:ℝ)≤1)
      (stage:ℕ) (state:State) (low:ℝ)
      (analytic:PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state)
      (grade : m₁+1≤(blocks.block (stage+1)).grade),
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width*state.amplitude^(blocks.block stage).ε
      let σ := (terminalWidth:ℝ)*αt
      let Fn := installedPosition Fout state.position σ
      let Din := originalTransferDemand g Fn σ state.amplitude
      let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
        native.cutoff state.position Din
      let Fbar := installedPosition Fout pair.1 σ
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ (y:Model),y∈V →
      ∀ (N:NormalMeanChart Fibre qFrame Fbar e σ),y∈N.domain → AffineMeasuredShapeChart tensor Fbar e σ y actual N →
      N.row y=field y → fderiv ℝ N.row y=fderiv ℝ field y →
      N.metric=(fun _=>metric) →
      N.forcing=ᶠ[𝓝 y] integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val →
      ∀ tol:ℝ,
      let old := (originalModel₀ terminalWidth i a (centers i)) y
      let fast := originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (η d₀:ℝ),0<η → 0<d₀ → η+tol≤δ₁ →
      ∀ {I:Type*} [Fintype I] (P:SmoothPartitionOfUnity I IM M (univ:Set M))
        (es:I→OpenPartialHomeomorph M Model) (maximal:∀ l,es l∈IsManifold.maximalAtlas IM ∞ M)
        (c:I→Model) (r:I→ℝ) (active:I→Set Model),
        (∀ l,tsupport (P l:M→ℝ)⊆(es l).source∩(es l) ⁻¹' Metric.ball (c l) (r l/2)) →
        (∀ l,Metric.closedBall (c l) (r l)⊆(es l).target∩active l) →
      ∀ l:I,es l=e →
      let part:=materialChartPart e (P l)
      let gain:=exitGainPrice (n:=n) (blocks.block stage) (blocks.block (stage+1)).grade low
      let cost:=‖integerFeedbackStressRead tensor‖*gain
      let H:=1+((d₁:ℝ)+1)*(tol+Kvalue+η)
      let fee:=cost*(2^d₁+K*(d₁.factorial:ℝ)*(2+H)^d₁)
      ∃ δloc>0,δloc≤d₀ ∧ δloc≤β ∧ Metric.closedBall y δloc⊆N.domain ∧
        ∀ (v:FiniteInstallationFamily.Scale),(v:ℝ)≤δloc → ∀ ξ∈Metric.closedBall y (v:ℝ),∀ k≤d₁,
          (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z=>part z • fullRowDemand ((N.metric) z) (N.row z) (N.forcing z)) ξ‖≤fee ∧
          (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z=>part z • fullKernelDemand ((N.metric) z) (N.row z) (N.forcing z)) ξ‖≤fee := by
  intro m₁
  obtain ⟨Kvalue,hval,rows⟩ := reached_normal_row_on_purchased_subball
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (blocks:=blocks) (tensor:=tensor) basis₀ chart charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw d₁ L α₀ hα
  refine ⟨Kvalue,hval,?_⟩
  intro a centers start small stage state low analytic grade i native e β σ Fn Din pair Fbar w₀ V w
    frame f₀ f₁ base strength₁ moved actual field column y yV N yN affine value deriv met germ
    tol old fast «near» η d₀ hη hd₀ margin I _ P es maximal c r active sub inside l owner part gain cost H fee
  have tube := original_mean_reader_at_reached_row (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q)
    (seeds:=seeds) (rawSmooth:=rawSmooth) (tensor:=tensor) basis₀ chart charts solve hs rangeχ marked
    imm rad geom rot hd hsf hds hw metric m₁ δ₁ K bought terminalWidth a (centers i) y yV
  have at₀ : ‖field y-old‖≤tol :=
    clm_norm_sub_le_of_dist_le
      ((le_max_left _ (_root_.Dist.dist (fderiv ℝ field y) fast)).trans «near».le)
  have atCenter := tube (field y) (at₀.trans (by linarith only [hη,margin]))
  obtain ⟨δR,hR,capR,_,βR,domR,rj⟩ := rows a centers start small stage state low analytic grade column
    y yV N yN affine value deriv metric K atCenter.1 tol «near» η d₀ hη hd₀
  obtain ⟨δF,hF,_,_,_,fj⟩ := reached_normal_forcing_price_on_subball
    (width:=width) (pulseWidth:=pulseWidth) (rooms:=rooms) (hh:=hh) (place:=place)
    (U:=U) (seed:=seed) (spray:=spray) (q:=q) (doors:=doors) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (tensor:=tensor) (blocks:=blocks) a centers start small stage state L α₀ low smoothFout analytic
    N y yN yV germ d₀ hd₀
  obtain ⟨δW,hW,wj⟩ := finite_material_part_weight_scale P es maximal c r active sub inside d₁
  let δloc:=min δR (min δF δW)
  have δr : δloc≤δR := min_le_left _ _
  have δf : δloc≤δF := (min_le_right _ _).trans (min_le_left _ _)
  have δw : δloc≤δW := (min_le_right _ _).trans (min_le_right _ _)
  have region := (Metric.closedBall_subset_closedBall δr).trans domR
  refine ⟨δloc,lt_min hR (lt_min hF hW),δr.trans capR,δr.trans βR,region.trans inter_subset_left,?_⟩
  intro v hv ξ hξ k hk
  have inR := rj v (hv.trans δr)
  have inF := (fj v (hv.trans (δr.trans βR)) d₁ ((Nat.le_max_right _ _).trans
    ((Nat.le_succ _).trans grade))).2
  have wPaid := (wj v (hv.trans δw) l).1
  have purchase := finite_euclidean_material_partition P es maximal c r active sub inside
  have weightSmooth : ContDiff ℝ ∞ part := by simpa only [part,←owner] using (purchase.1 l).1
  have weights : WeightedJetBound d₁ v (Metric.closedBall y (v:ℝ)) part 1 := by
    refine ⟨zero_le_one,?_⟩
    intro t ht p hp
    simpa only [part,←owner] using wPaid.2 t ht p (mem_univ p)
  have force : WeightedJetBound d₁ v (Metric.closedBall y (v:ℝ)) N.forcing cost :=
    ⟨inF.1,fun t ht p hp=>inF.2 t ht p (Metric.closedBall_subset_closedBall (hv.trans δf) hp)⟩
  have atξ := tube (N.row ξ) (((inR.1 ξ hξ).2).trans margin)
  have order : d₁≤m₁ := le_max_right _ _
  have shortR : FullMetricRowJetPrice metric d₁ K (N.row ξ) :=
    ⟨atξ.1.1,atξ.1.2.1,atξ.1.2.2.1,fun t ht=>atξ.1.2.2.2 t (ht.trans order)⟩
  have shortP : FullMeanReaderJetPrice metric d₁ K (N.row ξ) :=
    ⟨atξ.2.1,fun t ht=>atξ.2.2.1 t (ht.trans order),atξ.2.2.2.1,
      fun t ht=>atξ.2.2.2.2 t (ht.trans order)⟩
  have atN := (region (Metric.closedBall_subset_closedBall hv hξ)).1
  have priced := FullMeanReaderJetPrice.dilated_weighted_demand_parts metric positive N.row N.forcing part
    N.openDomain N.rowSmooth N.forcingSmooth weightSmooth.contDiffOn v d₁ inR.2 force weights ξ atN hξ K shortR shortP k hk
  simpa only [met,fee,H,one_mul] using priced

include hh in
/-- Apply the normal chart construction to the physical transfer state. Its
global map is the smoothed correction pair's installed position, and its
forcing near the sample is the chart reading of the tensor from that pair. -/
theorem reached_normal_mean_chart_rank_domain_at_source_order (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : State) (L α₀ low : ℝ)
    (smoothFout : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (order : ℕ) (source : PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state) :
    let i := rooms.chart a
    let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
    let e := native.chart i
    let β := state.width*state.amplitude^(blocks.block stage).ε
    let σ := (terminalWidth:ℝ)*αt
    let Fn := installedPosition Fout state.position σ
    let Din := originalTransferDemand g Fn σ state.amplitude
    let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
      native.cutoff state.position Din
    let Fbar := installedPosition Fout pair.1 σ
    let field := smoothed₀ terminalWidth a centers start small stage state
    let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
    ∀ y∈e.target,Surjective (field y) → ∀ v sg radius,
      OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg radius →
      ∃ chart : NormalMeanChart Fibre qFrame Fbar e σ,
        chart.domain=e.target∩{z | Surjective (chart.row z)} ∧ ContDiffOn ℝ ∞ forcing e.target ∧
        (let w₀ := funded i (centers i) start
         let w := workingShapeWindow w₀ (w₀.point ⁻¹' roomBase a) (w₀.point ⁻¹' roomBase a)
         let frame := actualFrame a i w
         let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
         let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
         let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
         AffineMeasuredShapeChart tensor Fbar e σ y (fun z=>(moved z).comp ((terminalHeldStrength frame w.C) z)) chart) ∧
        y∈chart.domain ∧ chart.domain⊆e.target ∧ chart.stress=tensor ∧ chart.metric=(fun _=>metric) ∧
        chart.row y=field y ∧ fderiv ℝ chart.row y=fderiv ℝ field y ∧ chart.forcing=ᶠ[𝓝 y] forcing := by
  intro i native e β σ Fn Din pair Fbar field forcing y hy epi v sg radius node
  let w₀ := funded i (centers i) start
  let V := w₀.point ⁻¹' roomBase a
  let w := workingShapeWindow w₀ V V
  let frame := actualFrame a i w
  let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
  let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
  let G := Fbar ∘ (e.symm : Model→M)
  let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
  let weight₁ := terminalHeldStrength frame w.C
  let combined (z : Model) := (moved z).comp (weight₁ z)
  have facts := source.native_source small
  have hf : ContMDiff IM 𝓘(ℝ,Target) ∞ Fbar := facts.1
  have hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) Fbar x) := facts.2.1
  obtain ⟨hs,inj⟩ := physical_chart_immersion Fbar hf hi e (native.maximal i)
  let off := (terminalWidth:ℝ)⁻¹ • Fbar ((pull i) (centers i))
  have centered (z : Model) : f₁ z=(terminalWidth:ℝ)⁻¹ • G z-off :=
    smul_sub (terminalWidth:ℝ)⁻¹ _ _
  have property := scaled_terminal_shape_reading tensor e.open_target G f₁ hs (terminalWidth:ℝ)
    terminalWidth.property αt off centered moved weight₁
  have normal (z : Model) (hz : z∈e.target) (q₁ : ObsOut) :
      combined z q₁∈firstJetNormal (fderiv ℝ G z) := by
    rw [←(property z hz).1]
    change GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ z)).starProjection (firstJetNormal (fderiv ℝ f₀ z)).starProjection
      (terminalCarrierFrame w frame z (weight₁ z q₁))∈_
    rw [GlobalEmbedding.NormalPolar.actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have inputSmooth : ContMDiff IM 𝓘(ℝ,Target) ∞ Fn :=
    smoothFout.add (contMDiff_const_rescale state.position state.smooth σ)
  have input := incoming_tensor_total_contMDiff g Fn inputSmooth state.positive.ne' Din
    (originalTransferDemand_spec g Fn σ state.amplitude state.positive)
  have output := (smoothedCorrectionPair_spec (blocks.block stage).grade β native.part native.chart
    native.maximal native.subordinate native.cutoff (fun j => (native.regular j).1)
    (fun j => (native.regular j).2.1) (fun j => (native.regular j).2.2)
    state.position state.smooth Din input).2.2.2
  have hfo : ContDiffOn ℝ ∞ forcing e.target :=
    (integerFeedbackStressRead tensor).contDiff.comp_contDiffOn
      (chartTensorField_contDiffOn e (native.maximal i) pair.2.val output)
  obtain ⟨N,domain,data⟩ := OriginalMeasuredSignedNode.normal_mean_chart_rank_domain tensor metric positive coords Fbar e σ e.target
    e.open_target Subset.rfl y hy (native_terminal_ambient_dimension («D»:=«D») h₇ names)
    hs inj combined field normal (fun z hz => (property z hz).2) epi v sg radius node forcing hfo
  exact ⟨N,domain,hfo,data⟩

include hh in
theorem reached_normal_mean_chart_rank_domain (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : State) (L α₀ low : ℝ)
    (smoothFout : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (analytic : PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state) :
    let i := rooms.chart a
    let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
    let e := native.chart i
    let β := state.width*state.amplitude^(blocks.block stage).ε
    let σ := (terminalWidth:ℝ)*αt
    let Fn := installedPosition Fout state.position σ
    let Din := originalTransferDemand g Fn σ state.amplitude
    let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
      native.cutoff state.position Din
    let Fbar := installedPosition Fout pair.1 σ
    let field := smoothed₀ terminalWidth a centers start small stage state
    let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
    ∀ y∈e.target,Surjective (field y) → ∀ v sg radius,
      OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg radius →
      ∃ chart : NormalMeanChart Fibre qFrame Fbar e σ,
        chart.domain=e.target∩{z | Surjective (chart.row z)} ∧ ContDiffOn ℝ ∞ forcing e.target ∧
        (let w₀ := funded i (centers i) start
         let w := workingShapeWindow w₀ (w₀.point ⁻¹' roomBase a) (w₀.point ⁻¹' roomBase a)
         let frame := actualFrame a i w
         let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
         let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
         let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
         AffineMeasuredShapeChart tensor Fbar e σ y (fun z=>(moved z).comp ((terminalHeldStrength frame w.C) z)) chart) ∧
        y∈chart.domain ∧ chart.domain⊆e.target ∧ chart.stress=tensor ∧ chart.metric=(fun _=>metric) ∧
        chart.row y=field y ∧ fderiv ℝ chart.row y=fderiv ℝ field y ∧ chart.forcing=ᶠ[𝓝 y] forcing := by
  exact reached_normal_mean_chart_rank_domain_at_source_order
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (doors:=doors) (blocks:=blocks) (tensor:=tensor) metric positive coords a centers start small
    stage state L α₀ low smoothFout _ (analytic_correction_order_at_exit analytic)

include hh in
theorem reached_normal_mean_chart_affine (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : State) (L α₀ low : ℝ)
    (smoothFout : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (analytic : PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state) :
    let i := rooms.chart a
    let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
    let e := native.chart i
    let β := state.width*state.amplitude^(blocks.block stage).ε
    let σ := (terminalWidth:ℝ)*αt
    let Fn := installedPosition Fout state.position σ
    let Din := originalTransferDemand g Fn σ state.amplitude
    let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
      native.cutoff state.position Din
    let Fbar := installedPosition Fout pair.1 σ
    let field := smoothed₀ terminalWidth a centers start small stage state
    let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
    ∀ y∈e.target,Surjective (field y) → ∀ v sg radius,
      OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg radius →
      ∃ chart : NormalMeanChart Fibre qFrame Fbar e σ,
        (let w₀ := funded i (centers i) start
         let w := workingShapeWindow w₀ (w₀.point ⁻¹' roomBase a) (w₀.point ⁻¹' roomBase a)
         let frame := actualFrame a i w
         let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
         let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
         let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
         AffineMeasuredShapeChart tensor Fbar e σ y (fun z=>(moved z).comp ((terminalHeldStrength frame w.C) z)) chart) ∧
        y∈chart.domain ∧ chart.domain⊆e.target ∧ chart.stress=tensor ∧ chart.metric=(fun _=>metric) ∧
        chart.row y=field y ∧ fderiv ℝ chart.row y=fderiv ℝ field y ∧ chart.forcing=ᶠ[𝓝 y] forcing := by
  intro i native e β σ Fn Din pair Fbar field forcing y hy epi v sg radius node
  obtain ⟨N,_,_,h⟩ := reached_normal_mean_chart_rank_domain
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (doors:=doors) (blocks:=blocks) (tensor:=tensor) metric positive coords a centers start small
    stage state L α₀ low smoothFout analytic y hy epi v sg radius node
  exact ⟨N,h⟩

include hh in
theorem reached_normal_mean_chart (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ Q:Fibre,Q≠0→0<metric Q Q) (coords : Basis (Fin n) ℝ Model)
    (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : State) (L α₀ low : ℝ)
    (smoothFout : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (analytic : PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage state) :
    let i := rooms.chart a
    let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
    let e := native.chart i
    let β := state.width*state.amplitude^(blocks.block stage).ε
    let σ := (terminalWidth:ℝ)*αt
    let Fn := installedPosition Fout state.position σ
    let Din := originalTransferDemand g Fn σ state.amplitude
    let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
      native.cutoff state.position Din
    let Fbar := installedPosition Fout pair.1 σ
    let field := smoothed₀ terminalWidth a centers start small stage state
    let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
    ∀ y∈e.target,Surjective (field y) → ∀ v sg radius,
      OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg radius →
      ∃ chart : NormalMeanChart Fibre qFrame Fbar e σ,
        y∈chart.domain ∧ chart.domain⊆e.target ∧ chart.stress=tensor ∧ chart.metric=(fun _=>metric) ∧
        chart.row y=field y ∧ fderiv ℝ chart.row y=fderiv ℝ field y ∧ chart.forcing=ᶠ[𝓝 y] forcing := by
  intro i native e β σ Fn Din pair Fbar field forcing y hy epi v sg radius node
  obtain ⟨chart,_,rest⟩ := reached_normal_mean_chart_affine
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (hh:=hh) (place:=place)
    (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth)
    (doors:=doors) (blocks:=blocks) (tensor:=tensor) metric positive coords a centers start small
    stage state L α₀ low smoothFout analytic y hy epi v sg radius node
  exact ⟨chart,rest⟩


open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
/-- For both physical feedback exponents choose a single entry cap before the state.
The complete measured row and its forcing are then defined on the prescribed ball. -/
theorem reached_forcing_plateau_on_sampled_band (flight : Bool := true) (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (positive:∀ Q:Fibre,Q≠0→0<metric Q Q)
    (coords:Basis (Fin n) ℝ Model) :
    ∃ Kfast>0,∀ (J:ℕ),1≤J → ∀ (stage:ℕ) (K δ₁ tol η b limit:ℝ), 0<η → 0<b → 0<limit → η+tol≤δ₁ →
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
        (originalCutoffBody atlas chart i) qFrame metric (J+513) δ₁ K) →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ) (order:ℕ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      J+514≤order → state.amplitude≤entry →
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width*state.amplitude^(blocks.block stage).ε
      let σ := (terminalWidth:ℝ)*αt
      let Fn := installedPosition Fout state.position σ
      let Din := originalTransferDemand g Fn σ state.amplitude
      let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
        native.cutoff state.position Din
      let Fbar := installedPosition Fout pair.1 σ
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ v:Fibre,∀ sg radius:ℝ,
      OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg radius →
      let old:=(originalModel₀ terminalWidth i a (centers i)) y
      let fast:=originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        sampledFeedbackBand flight par x →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Fibre qFrame Fbar e σ,
          AffineMeasuredShapeChart tensor Fbar e σ y actual N ∧
          N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤limit ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δ₁ ∧
            FullMetricRowJetPrice metric (J+513) K (N.row z) ∧ FullMeanReaderJetPrice metric (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          ∃ graph:KernelAtlasChart N.row (N.row y).ker y,
            Metric.closedBall y (2*t)⊆graph.domain ∧ graph.domain⊆N.domain ∧
            graph.coordinates=(N.row y).ker.orthogonalProjectionOnto ∧
            ∀ z∈graph.domain,‖graph.inclusion z‖≤2 := by
  obtain ⟨Kfast,kp,purchase⟩ := reached_affine_row_on_sampled_band (flight:=flight)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks) basis₀ chart charts solve hs rangeχ
    marked imm rad geom rot hd hsf hds hw L α₀ hα
  refine ⟨Kfast,kp,?_⟩
  intro J ord stage K δ₁ tol η b limit hη hb hlim enough bought
  let motionCap:=min η (min limit ((1/8)/(1+|K|)))
  have den:0<1+|K|:=add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have positiveCap:0<motionCap:=lt_min hη (lt_min hlim (div_pos (by norm_num) den))
  have capη:motionCap≤η:=min_le_left _ _
  have capLim:motionCap≤limit:=(min_le_right _ _).trans (min_le_left _ _)
  have allowed:(1+|K|)*motionCap<(1:ℝ)/4:=by
    have le:motionCap≤(1/8)/(1+|K|):=(min_le_right _ _).trans (min_le_right _ _)
    have hit:motionCap*(1+|K|)≤1/8:=(le_div_iff₀ den).mp le
    rw [mul_comm]
    linarith only [hit]
  obtain ⟨entry,ep,go⟩ := purchase J ord stage K tol motionCap (2*b) positiveCap (by positivity)
  refine ⟨entry,ep,?_⟩
  intro a ha centers start small state low order standard highOrder blockExp grade cutoff i native e β σ Fn Din
    pair Fbar w₀ V w frame f₀ f₁ base strength₁ moved actual field column y hy v sg radius node
    old fast close par x band t source
  have centerData:=original_mean_reader_at_reached_row (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (tensor:=tensor)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw metric (J+513) δ₁ K bought
    terminalWidth a (centers i) y hy
  have centerClose : _root_.Dist.dist (field y) old<tol :=
    (le_max_left _ (_root_.Dist.dist (fderiv ℝ field y) fast)).trans_lt close
  have early:=centerData (field y)
    (clm_norm_sub_le_of_dist_le (centerClose.le.trans (by linarith only [hη,enough])))
  have hyTarget:y∈e.target:=by
    obtain ⟨gap,positiveGap,collars⟩:=rooms.native_interpolation_collars
    obtain ⟨_,_,inTarget,around⟩:=collars a ha centers terminalWidth small
    exact (inTarget (around 0 positiveGap.le y hy (Metric.mem_closedBall_self le_rfl))).2
  obtain ⟨N₀,domain,smoothSource,affine,atY,_,stress,met,val,deriv,_⟩ :=
    reached_normal_mean_chart_rank_domain_at_source_order (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
      metric positive coords a centers start small stage state L α₀ low smoothFout order highOrder
      y hyTarget early.1.1 v sg radius node
  obtain ⟨ht₂,broad,spaceBound,cost,move,moveJet,costJet⟩ := go a ha centers start small state low order standard highOrder
    blockExp grade cutoff column y hy N₀ affine val deriv metric early.1 close par x band
  have scale₂:(2*b)*Real.sqrt (state.amplitude^x)=2*t:=by dsimp only [t];ring
  have ht:0<t:=by rw [scale₂] at ht₂;linarith only [ht₂]
  have body:Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩e.target:=by
    simpa only [scale₂] using broad
  have nearAll (z:Model) (hz:z∈Metric.closedBall y (2*t)) :
      _root_.Dist.dist (N₀.row z,fderiv ℝ N₀.row z) (old,fast)<δ₁ := by
    have hz':z∈Metric.closedBall y ((2*b)*Real.sqrt (state.amplitude^x)):=by simpa only [scale₂] using hz
    have sh:_root_.Dist.dist (N₀.row z) (N₀.row y)≤η:=clm_dist_le_of_norm_sub_le ((move z hz').trans capη)
    have dh:_root_.Dist.dist (fderiv ℝ N₀.row z) (fderiv ℝ N₀.row y)≤η:=
      clm_dist_le_of_norm_sub_le ((moveJet z hz').trans capη)
    have step:_root_.Dist.dist (N₀.row z,fderiv ℝ N₀.row z) (N₀.row y,fderiv ℝ N₀.row y)≤η:=max_le sh dh
    have mid:_root_.Dist.dist (N₀.row y,fderiv ℝ N₀.row y) (old,fast)<tol:=by
      rw [val,deriv]
      exact close
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt step mid).trans_le enough)
  have atRow (z:Model) (hz:z∈Metric.closedBall y (2*t)) :=
    centerData (N₀.row z)
      (clm_norm_sub_le_of_dist_le ((le_max_left _ (_root_.Dist.dist (fderiv ℝ N₀.row z) fast)).trans (nearAll z hz).le))
  obtain ⟨N,domain',stress',met',row',frame',fit,agrees⟩ := N₀.forcingPlateau_rank_ball domain
    source smoothSource y t ht (fun z hz=>(body hz).2) (fun z hz=>(atRow z hz).1.1)
  have budget:tol+Kfast+motionCap≤tol+Kfast+η:=add_le_add le_rfl capη
  have atN:y∈N.domain:=fit (Metric.mem_closedBall_self (by positivity))
  have ready:FullMetricRowJetPrice metric (J+513) K (N.row y):=by simpa only [row',val] using early.1
  refine ⟨ht,N,?_,stress'.trans stress,met'.trans met,?_,?_,?_,?_,fun z hz=>⟨(body hz).1,fit hz⟩,
    agrees,?_,?_,?_,?_,?_⟩
  · obtain ⟨L,readRow,readFrame⟩:=affine
    exact ⟨L,row'.trans readRow,frame'.trans readFrame⟩
  · simpa only [row'] using val
  · simpa only [row'] using deriv
  · simpa only [domain',row'] using domain
  · simpa only [scale₂] using spaceBound.trans capLim
  · intro z hz
    simpa only [row'] using And.intro (nearAll z hz) (atRow z hz)
  · refine ⟨cost.1.trans budget, fun k hk z hz => ?_⟩
    simpa only [row',scale₂] using (cost.2 k hk z (by simpa only [scale₂] using hz)).trans budget
  · refine ⟨costJet.1.trans budget, fun k hk z hz => ?_⟩
    simpa only [row',scale₂] using (costJet.2 k hk z (by simpa only [scale₂] using hz)).trans budget
  · intro z hz
    have hz':z∈Metric.closedBall y ((2*b)*Real.sqrt (state.amplitude^x)):=by simpa only [scale₂] using hz
    simpa only [row'] using And.intro ((move z hz').trans capη) ((moveJet z hz').trans capη)
  · obtain ⟨graph,graphDomain,projected,included,_⟩:=
      exists_quantitative_normalized_kernel_graph N.row N.openDomain N.rowSmooth y atN (N.onto y atN)
    have price:=nativeKernelRowCost_le_of_rightInverse (N.row y) (N.onto y atN)
      (metricRowRightInverse metric (N.row y)) ready.2.1 ready.2.2.1
    have fitGraph:Metric.closedBall y (2*t)⊆graph.domain:=by
      intro z hz
      rw [graphDomain]
      refine ⟨fit hz,?_⟩
      have motion:‖N.row z-N.row y‖≤motionCap:=by
        simpa only [row',scale₂] using
          move z (show z∈Metric.closedBall y ((2*b)*Real.sqrt (state.amplitude^x)) by simpa only [scale₂] using hz)
      have fee:nativeKernelRowCost (N.row y) (N.onto y atN)≤1+|K|:=price.trans (add_le_add le_rfl (le_abs_self K))
      exact (mul_le_mul fee motion (ContinuousLinearMap.opNorm_nonneg _) den.le).trans_lt allowed
    exact ⟨graph,fitGraph,by rw [graphDomain];exact inter_subset_left,projected,included⟩

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem reached_forcing_plateau_at_source_order_with_motion (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (positive:∀ Q:Fibre,Q≠0→0<metric Q Q)
    (coords:Basis (Fin n) ℝ Model) :
    ∃ Kfast>0,∀ (J:ℕ),1≤J → ∀ (stage:ℕ) (K δ₁ tol η b limit:ℝ), 0<η → 0<b → 0<limit → η+tol≤δ₁ →
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
        (originalCutoffBody atlas chart i) qFrame metric (J+513) δ₁ K) →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ) (order:ℕ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      J+514≤order → state.amplitude≤entry →
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width*state.amplitude^(blocks.block stage).ε
      let σ := (terminalWidth:ℝ)*αt
      let Fn := installedPosition Fout state.position σ
      let Din := originalTransferDemand g Fn σ state.amplitude
      let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
        native.cutoff state.position Din
      let Fbar := installedPosition Fout pair.1 σ
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ v:Fibre,∀ sg radius:ℝ,
      OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg radius →
      let old:=(originalModel₀ terminalWidth i a (centers i)) y
      let fast:=originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Fibre qFrame Fbar e σ,
          AffineMeasuredShapeChart tensor Fbar e σ y actual N ∧
          N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤limit ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δ₁ ∧
            FullMetricRowJetPrice metric (J+513) K (N.row z) ∧ FullMeanReaderJetPrice metric (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          (∀ z∈Metric.closedBall y (2*t),‖N.row z-N.row y‖≤η ∧
            ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η) ∧
          ∃ graph:KernelAtlasChart N.row (N.row y).ker y,
            Metric.closedBall y (2*t)⊆graph.domain ∧ graph.domain⊆N.domain ∧
            graph.coordinates=(N.row y).ker.orthogonalProjectionOnto ∧
            ∀ z∈graph.domain,‖graph.inclusion z‖≤2 := by
  exact reached_forcing_plateau_on_sampled_band (flight:=false) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
    (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap)
    (τ:=τ) (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout metric positive coords

open MeasureTheory GlobalEmbedding.Offline in
include hh rawSmooth in
theorem reached_forcing_plateau_at_source_order (basis₀ : Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (positive:∀ Q:Fibre,Q≠0→0<metric Q Q)
    (coords:Basis (Fin n) ℝ Model) :
    ∃ Kfast>0,∀ (J:ℕ),1≤J → ∀ (stage:ℕ) (K δ₁ tol η b limit:ℝ), 0<η → 0<b → 0<limit → η+tol≤δ₁ →
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) tensor g
        (originalCutoffBody atlas chart i) qFrame metric (J+513) δ₁ K) →
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:State) (low:ℝ) (order:ℕ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      J+514≤order → state.amplitude≤entry →
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width*state.amplitude^(blocks.block stage).ε
      let σ := (terminalWidth:ℝ)*αt
      let Fn := installedPosition Fout state.position σ
      let Din := originalTransferDemand g Fn σ state.amplitude
      let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
        native.cutoff state.position Din
      let Fbar := installedPosition Fout pair.1 σ
      let w₀ := funded i (centers i) start
      let V := w₀.point ⁻¹' roomBase a
      let w := workingShapeWindow w₀ V V
      let frame := actualFrame a i w
      let f₀ := nativePosition (Fout ∘ (pull i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pull i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := smoothed₀ terminalWidth a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ v:Fibre,∀ sg radius:ℝ,
      OriginalMeasuredSignedNode tensor metric coords (field y) (fderiv ℝ field y) v sg radius →
      let old:=(originalModel₀ terminalWidth i a (centers i)) y
      let fast:=originalFast₀ terminalWidth basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (par:PhysicalFeedbackParameters n stage) (x:ℝ),
        (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        let t:=b*Real.sqrt (state.amplitude^x)
        let source:=integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
        ∃ ht:0<t,∃ N:NormalMeanChart Fibre qFrame Fbar e σ,
          AffineMeasuredShapeChart tensor Fbar e σ y actual N ∧
          N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
          N.row y=field y ∧ fderiv ℝ N.row y=fderiv ℝ field y ∧
          N.domain=e.target∩{z | Surjective (N.row z)} ∧
          2*t≤limit ∧
          Metric.closedBall y (2*t)⊆atlas.observationSet centers terminalWidth i∩N.domain ∧
          (∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] source) ∧
          (∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (old,fast)<δ₁ ∧
            FullMetricRowJetPrice metric (J+513) K (N.row z) ∧ FullMeanReaderJetPrice metric (J+513) K (N.row z)) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) N.row (tol+Kfast+η) ∧
          WeightedJetBound J ⟨2*t,by positivity⟩ (Metric.closedBall y (2*t)) (fderiv ℝ N.row) (tol+Kfast+η) ∧
          ∃ graph:KernelAtlasChart N.row (N.row y).ker y,
            Metric.closedBall y (2*t)⊆graph.domain ∧ graph.domain⊆N.domain ∧
            graph.coordinates=(N.row y).ker.orthogonalProjectionOnto ∧
            ∀ z∈graph.domain,‖graph.inclusion z‖≤2 := by
  obtain ⟨Kfast,hK,all⟩ := reached_forcing_plateau_at_source_order_with_motion
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (tensor:=tensor) (blocks:=blocks) basis₀ chart charts solve hs
    rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα smoothFout metric positive coords
  refine ⟨Kfast,hK,?_⟩
  intro J ord stage K δ₁ tol η b limit hη hb hl enough bought
  obtain ⟨entry,he,go⟩ := all J ord stage K δ₁ tol η b limit hη hb hl enough bought
  refine ⟨entry,he,?_⟩
  intro a ha centers start small state low order standard highOrder blockExp grade cutoff i native e β σ Fn Din
    pair Fbar w₀ V w frame f₀ f₁ base strength₁ moved actual field column y hy v sg radius node
    old fast «near» par x band t source
  obtain ⟨ht,N,aff,stress,met,val,der,dom,lim,body,forces,prices,A,B₁,_,graph⟩ :=
    go a ha centers start small state low order standard highOrder blockExp grade cutoff column y hy
      v sg radius node «near» par x band
  exact ⟨ht,N,aff,stress,met,val,der,dom,lim,body,forces,prices,A,B₁,graph⟩

end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
